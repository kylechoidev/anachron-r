#!/usr/bin/env python3
"""Differential unit tests for gen32.py lifted x86-32 integer ops vs Unicorn.
Compiles lifted C via gcc -std=c99 -O2 -Wall -Wextra -Werror and verifies exact
register, EIP, flag, and memory parity on edge cases.
usage: python3 recomp/test_gen32_ops.py"""
import ctypes as C
import os
import subprocess
import sys
import tempfile
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, 'recomp'))
import gen32
from unicorn import Uc, UC_ARCH_X86, UC_MODE_32, UC_HOOK_MEM_WRITE
from unicorn.x86_const import (
    UC_X86_REG_EAX, UC_X86_REG_ECX, UC_X86_REG_EDX, UC_X86_REG_EBX,
    UC_X86_REG_ESP, UC_X86_REG_EBP, UC_X86_REG_ESI, UC_X86_REG_EDI,
    UC_X86_REG_EIP, UC_X86_REG_EFLAGS, UC_CPU_X86_PENTIUM3,
)

REGS = [
    UC_X86_REG_EAX, UC_X86_REG_ECX, UC_X86_REG_EDX, UC_X86_REG_EBX,
    UC_X86_REG_ESP, UC_X86_REG_EBP, UC_X86_REG_ESI, UC_X86_REG_EDI,
]
BASE = 0x10000
DATA = 0x20000
STACK = 0x30000
MEMSZ = 0x40000


class CPU(C.Structure):
    _fields_ = [
        ('r', C.c_uint32 * 8),
        ('eip', C.c_uint32),
        ('flags', C.c_uint32),
        ('mem', C.c_void_p),
        ('wlog', C.c_uint32 * 16),
        ('nw', C.c_int),
    ]


class Gen32OpsDiffTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        # Catalog of (name, hex_bytes) placed at distinct 16-byte-aligned RVAs inside img.
        cls.ops = [
            # BSF / BSR (32-bit & 16-bit, reg & mem)
            ('bsf32_rr', '0fbcd0'),           # bsf edx, eax
            ('bsr32_rr', '0fbdd0'),           # bsr edx, eax
            ('bsf32_rm', '0fbc16'),           # bsf edx, dword ptr [esi]
            ('bsr32_rm', '0fbd16'),           # bsr edx, dword ptr [esi]
            ('bsf16_rr', '660fbcd0'),         # bsf dx, ax
            ('bsr16_rr', '660fbdd0'),         # bsr dx, ax
            ('bsf16_rm', '660fbc16'),         # bsf dx, word ptr [esi]
            ('bsr16_rm', '660fbd16'),         # bsr dx, word ptr [esi]
            # SHLD / SHRD (32-bit & 16-bit, cl & imm8, reg & mem)
            ('shld32_cl', '0fa5c2'),          # shld edx, eax, cl
            ('shrd32_cl', '0fadc2'),          # shrd edx, eax, cl
            ('shld32_i1', '0fa4c201'),        # shld edx, eax, 1
            ('shld32_i16', '0fa4c210'),       # shld edx, eax, 16
            ('shld32_i31', '0fa4c21f'),       # shld edx, eax, 31
            ('shrd32_i1', '0facc201'),        # shrd edx, eax, 1
            ('shrd32_i16', '0facc210'),       # shrd edx, eax, 16
            ('shrd32_i31', '0facc21f'),       # shrd edx, eax, 31
            ('shld32_m_cl', '0fa506'),        # shld dword ptr [esi], eax, cl
            ('shrd32_m_cl', '0fad06'),        # shrd dword ptr [esi], eax, cl
            ('shld16_cl', '660fa5c2'),        # shld dx, ax, cl
            ('shrd16_cl', '660fadc2'),        # shrd dx, ax, cl
            ('shld16_i0', '660fa4c200'),      # shld dx, ax, 0
            ('shld16_i15', '660fa4c20f'),     # shld dx, ax, 15
            ('shld16_i16', '660fa4c210'),     # shld dx, ax, 16
            ('shrd16_i15', '660facc20f'),     # shrd dx, ax, 15
            ('shrd16_i16', '660facc210'),     # shrd dx, ax, 16
            ('shld16_m_i4', '660fa40604'),    # shld word ptr [esi], ax, 4
            ('shrd16_m_i4', '660fac0604'),    # shrd word ptr [esi], ax, 4
            # repz ret
            ('repz_ret', 'f3c3'),             # repz ret
            # bswap
            ('bswap_eax', '0fc8'),            # bswap eax
            ('bswap_edx', '0fca'),            # bswap edx
            # bt / bts / btr / btc (reg & mem, imm8 & reg, 32-bit & 16-bit)
            ('bt32_rr', '0fa3c2'),            # bt edx, eax
            ('bts32_rr', '0fabc2'),           # bts edx, eax
            ('btr32_rr', '0fb3c2'),           # btr edx, eax
            ('btc32_rr', '0fbbc2'),           # btc edx, eax
            ('bt32_ri', '0fbae205'),          # bt edx, 5
            ('bts32_ri', '0fbaeaa5'),         # bts edx, 0xa5
            ('btr32_ri', '0fbaf21f'),         # btr edx, 31
            ('btc32_ri', '0fbafa00'),         # btc edx, 0
            ('bt16_rr', '660fa3c2'),          # bt dx, ax
            ('bts16_rr', '660fabc2'),         # bts dx, ax
            ('bt32_mr', '0fa306'),            # bt dword ptr [esi], eax
            ('bts32_mr', '0fab06'),           # bts dword ptr [esi], eax
            ('btr32_mr', '0fb306'),           # btr dword ptr [esi], eax
            ('btc32_mr', '0fbb06'),           # btc dword ptr [esi], eax
            ('bt32_mi', '0fba2607'),          # bt dword ptr [esi], 7
            ('lock_bts32_mi', 'f00fba2e05'),  # lock bts dword ptr [esi], 5
            ('bt16_mr', '660fa306'),          # bt word ptr [esi], ax
            ('bts16_mr', '660fab06'),         # bts word ptr [esi], ax
            # cmovcc (32-bit & 16-bit, reg & mem)
            ('cmove32_rr', '0f44d0'),         # cmove edx, eax
            ('cmovne32_rr', '0f45d0'),        # cmovne edx, eax
            ('cmovl32_rr', '0f4cd0'),         # cmovl edx, eax
            ('cmovge32_rr', '0f4dd0'),        # cmovge edx, eax
            ('cmovbe32_rm', '0f4616'),        # cmovbe edx, dword ptr [esi]
            ('cmovg16_rr', '660f4fd0'),       # cmovg dx, ax
            # xadd / lock xadd (8, 16, 32, reg, mem, self-alias)
            ('xadd32_rr', '0fc1c2'),          # xadd edx, eax
            ('xadd32_self', '0fc1c0'),        # xadd eax, eax
            ('lock_xadd32_m', 'f00fc106'),    # lock xadd dword ptr [esi], eax
            ('xadd32_m_alias', '0fc136'),     # xadd dword ptr [esi], esi
            ('xadd16_rr', '660fc1c2'),        # xadd dx, ax
            ('xadd8_rr', '0fc0c2'),           # xadd dl, al
            # cmpxchg / lock cmpxchg (8, 16, 32, reg & mem)
            ('cmpxchg32_rr', '0fb1ca'),       # cmpxchg edx, ecx
            ('lock_cmpxchg32_m', 'f00fb10e'), # lock cmpxchg dword ptr [esi], ecx
            ('cmpxchg16_rr', '660fb1ca'),     # cmpxchg dx, cx
            ('cmpxchg8_rr', '0fb0ca'),        # cmpxchg dl, cl
            # lock inc / lock dec
            ('lock_inc32_m', 'f0ff06'),       # lock inc dword ptr [esi]
            ('lock_dec32_m', 'f0ff0e'),       # lock dec dword ptr [esi]
            # pushfd / popfd / sahf / lahf / cwd
            ('pushfd', '9c'),
            ('popfd', '9d'),
            ('sahf', '9e'),
            ('lahf', '9f'),
            ('cwd', '6699'),
        ]
        cls.tmp = tempfile.TemporaryDirectory()
        img = bytearray(len(cls.ops) * 16 + 64)
        seen = {}
        cls.addrs = {}
        for idx, (name, hx) in enumerate(cls.ops):
            b = bytes.fromhex(hx)
            off = idx * 16
            img[off:off + len(b)] = b
            seen[off] = len(b)
            cls.addrs[name] = BASE + off
        cls.img = bytes(img)
        c_path = os.path.join(cls.tmp.name, 'ops.c')
        so_path = os.path.join(cls.tmp.name, 'ops.so')
        old_blocks = os.environ.pop('GEN_BLOCKS', None)
        try:
            gen32.emit(BASE, img, seen, c_path, 'step')
        finally:
            if old_blocks is not None:
                os.environ['GEN_BLOCKS'] = old_blocks
        # Ensure every single op was lifted (0 unlifted)
        with open(c_path + '.tab') as tf:
            tab_lines = [l for l in tf.read().splitlines() if l.strip()]
        assert len(tab_lines) == len(cls.ops), f'expected {len(cls.ops)} lifted ops, got {len(tab_lines)}'
        subprocess.run(
            ['gcc', '-std=c99', '-O2', '-Wall', '-Wextra', '-Wno-misleading-indentation', '-Werror',
             '-shared', '-fPIC', f'-DMASK={MEMSZ - 1:#x}u',
             f'-I{os.path.join(ROOT, "recomp")}', c_path, '-o', so_path],
            check=True,
        )
        cls.so = C.CDLL(so_path)
        cls.so.step.argtypes = [C.POINTER(CPU)]
        cls.uc = Uc(UC_ARCH_X86, UC_MODE_32)
        cls.uc.ctl_set_cpu_model(UC_CPU_X86_PENTIUM3)
        cls.uc.mem_map(0, MEMSZ)
        cls.uc.mem_write(BASE, cls.img)
        cls.mine = (C.c_uint8 * MEMSZ)()
        C.memmove(C.addressof(cls.mine) + BASE, cls.img, len(cls.img))
        cls.writes = []
        cls.uc.hook_add(UC_HOOK_MEM_WRITE, lambda u, t, a, s, v, d: cls.writes.extend(range(a, a + s)))

    @classmethod
    def tearDownClass(cls):
        cls.tmp.cleanup()

    def check(self, name, regs=None, flags=0x202, mem_init=None, flag_mask=0x8c5):
        addr = self.addrs[name]
        r = [0, 0, 0, 0, STACK, 0, DATA + 0x100, DATA + 0x200]
        if regs:
            for k, v in regs.items():
                r[k] = v & 0xffffffff
        # Reset data/stack slice touched
        if mem_init:
            for a, b in mem_init.items():
                C.memmove(C.addressof(self.mine) + a, b, len(b))
                self.uc.mem_write(a, b)
        # Run Unicorn
        for ur, v in zip(REGS, r):
            self.uc.reg_write(ur, v)
        self.uc.reg_write(UC_X86_REG_EFLAGS, flags | 2)
        self.writes.clear()
        self.uc.emu_start(addr, 0, count=1)
        want_r = [self.uc.reg_read(ur) for ur in REGS]
        want_eip = self.uc.reg_read(UC_X86_REG_EIP)
        want_fl = self.uc.reg_read(UC_X86_REG_EFLAGS)

        # Run lifted C
        cpu = CPU()
        cpu.r[:] = r
        cpu.eip = addr
        cpu.flags = flags
        cpu.mem = C.addressof(self.mine)
        cpu.nw = 0
        rc = self.so.step(C.byref(cpu))
        self.assertEqual(rc, 1, f'{name} returned {rc}')

        self.assertEqual(list(cpu.r), want_r, f'{name} regs mismatch (init={r})')
        self.assertEqual(cpu.eip, want_eip, f'{name} eip mismatch')
        self.assertEqual(
            cpu.flags & flag_mask, want_fl & flag_mask,
            f'{name} flags mismatch: got={cpu.flags & flag_mask:#x} want={want_fl & flag_mask:#x} mask={flag_mask:#x}'
        )
        touched = set(self.writes) | set(cpu.wlog[:cpu.nw])
        for a in touched:
            got_b = self.mine[a]
            want_b = self.uc.mem_read(a, 1)[0]
            self.assertEqual(got_b, want_b, f'{name} mem[{a:#x}] mismatch: got={got_b:#x} want={want_b:#x}')
        # Clean up touched memory
        for a in touched:
            self.mine[a] = 0
            self.uc.mem_write(a, b'\x00')
        if mem_init:
            for a, b in mem_init.items():
                z = bytes(len(b))
                C.memmove(C.addressof(self.mine) + a, z, len(z))
                self.uc.mem_write(a, z)

    def test_bsf_bsr(self):
        vals32 = [0, 1, 2, 0x80, 0x8000, 0x10000, 0x80000000, 0xffffffff, 0x12340000]
        for v in vals32:
            for op in ('bsf32_rr', 'bsr32_rr'):
                self.check(op, {0: v, 2: 0xdeadbeef}, flags=0x202, flag_mask=0x8c5)
                self.check(op, {0: v, 2: 0xdeadbeef}, flags=0xa47, flag_mask=0x8c5)
            for op in ('bsf32_rm', 'bsr32_rm'):
                self.check(op, {2: 0xdeadbeef}, mem_init={DATA + 0x100: v.to_bytes(4, 'little')}, flag_mask=0x8c5)
        vals16 = [0, 1, 2, 0x10, 0x8000, 0xffff, 0x1230]
        for v in vals16:
            for op in ('bsf16_rr', 'bsr16_rr'):
                self.check(op, {0: 0xabcd0000 | v, 2: 0xdeadbeef}, flag_mask=0x8c5)
            for op in ('bsf16_rm', 'bsr16_rm'):
                self.check(op, {2: 0xdeadbeef}, mem_init={DATA + 0x100: v.to_bytes(2, 'little')}, flag_mask=0x8c5)

    def test_shld_shrd(self):
        counts = [0, 1, 2, 7, 15, 16, 17, 20, 31, 32, 33, 63, 64, 65]
        pairs32 = [(0x9abcdef0, 0x12345678), (0, 0), (0xffffffff, 0), (0, 0xffffffff), (0x80000001, 0x40000002)]
        for dst, src in pairs32:
            for cnt in counts:
                for op in ('shld32_cl', 'shrd32_cl'):
                    self.check(op, {0: src, 1: cnt, 2: dst}, flags=0x202, flag_mask=0x8c5)
                    self.check(op, {0: src, 1: cnt, 2: dst}, flags=0xac5, flag_mask=0x8c5)
                for op in ('shld32_m_cl', 'shrd32_m_cl'):
                    self.check(op, {0: src, 1: cnt}, mem_init={DATA + 0x100: dst.to_bytes(4, 'little')}, flag_mask=0x8c5)
        for op in ('shld32_i1', 'shld32_i16', 'shld32_i31', 'shrd32_i1', 'shrd32_i16', 'shrd32_i31'):
            self.check(op, {0: 0x12345678, 2: 0x9abcdef0}, flag_mask=0x8c5)
        pairs16 = [(0x9abc, 0x5678), (0, 0), (0xffff, 0), (0, 0xffff), (0x8001, 0x4002)]
        for dst, src in pairs16:
            for cnt in counts:
                for op in ('shld16_cl', 'shrd16_cl'):
                    self.check(op, {0: 0x11110000 | src, 1: cnt, 2: 0x22220000 | dst}, flag_mask=0x8c5)
        for op in ('shld16_i0', 'shld16_i15', 'shld16_i16', 'shrd16_i15', 'shrd16_i16'):
            self.check(op, {0: 0x5678, 2: 0x9abc}, flag_mask=0x8c5)
        for op in ('shld16_m_i4', 'shrd16_m_i4'):
            self.check(op, {0: 0x5678}, mem_init={DATA + 0x100: (0x9abc).to_bytes(2, 'little')}, flag_mask=0x8c5)

    def test_repz_ret(self):
        self.check('repz_ret', mem_init={STACK: (BASE + 0x20).to_bytes(4, 'little')}, flag_mask=0x8c5)

    def test_bswap(self):
        for v in (0, 1, 0x12345678, 0xdeadbeef, 0x80000001):
            self.check('bswap_eax', {0: v}, flags=0xa45, flag_mask=0x8c5)
            self.check('bswap_edx', {2: v}, flags=0x202, flag_mask=0x8c5)

    def test_bt_ops(self):
        for bit in (0, 1, 5, 15, 16, 31, 32, 33, 63, 0xffffffff):
            for val in (0, 1, 0x80000000, 0xa5a55a5a, 0xffffffff):
                for op in ('bt32_rr', 'bts32_rr', 'btr32_rr', 'btc32_rr'):
                    self.check(op, {0: bit, 2: val}, flag_mask=0x1)  # only CF defined
        for op in ('bt32_ri', 'bts32_ri', 'btr32_ri', 'btc32_ri'):
            for val in (0, 0x21, 0x80000001, 0xffffffff):
                self.check(op, {2: val}, flag_mask=0x1)
        for bit in (0, 1, 15, 16, 17, 31, 0xffff):
            for op in ('bt16_rr', 'bts16_rr'):
                self.check(op, {0: bit, 2: 0xdead5a5a}, flag_mask=0x1)
        # Memory bit test with positive, large, and negative register bit indices!
        block = bytes(range(1, 65))
        for bit in (0, 1, 7, 31, 32, 33, 63, -1, -31, -32, -33, -64):
            for op in ('bt32_mr', 'bts32_mr', 'btr32_mr', 'btc32_mr'):
                self.check(op, {0: bit & 0xffffffff, 6: DATA + 0x120}, mem_init={DATA + 0x100: block}, flag_mask=0x1)
        for bit in (0, 1, 15, 16, 31, -1, -16, -17):
            for op in ('bt16_mr', 'bts16_mr'):
                self.check(op, {0: bit & 0xffff, 6: DATA + 0x120}, mem_init={DATA + 0x100: block}, flag_mask=0x1)
        for op in ('bt32_mi', 'lock_bts32_mi'):
            self.check(op, {6: DATA + 0x100}, mem_init={DATA + 0x100: (0x00000080).to_bytes(4, 'little')}, flag_mask=0x1)

    def test_cmovcc(self):
        flag_combos = [0x202, 0x242, 0x282, 0xa02, 0xa82, 0x203, 0x243]
        for fl in flag_combos:
            for op in ('cmove32_rr', 'cmovne32_rr', 'cmovl32_rr', 'cmovge32_rr', 'cmovg16_rr'):
                self.check(op, {0: 0x11223344, 2: 0xaabbccdd}, flags=fl, flag_mask=0x8c5)
            self.check('cmovbe32_rm', {2: 0xaabbccdd}, flags=fl,
                       mem_init={DATA + 0x100: (0x55667788).to_bytes(4, 'little')}, flag_mask=0x8c5)

    def test_xadd_cmpxchg_lock(self):
        for a, b in [(0, 0), (1, 2), (0x7fffffff, 1), (0xffffffff, 1), (0x80000000, 0x80000000)]:
            self.check('xadd32_rr', {0: a, 2: b}, flag_mask=0x8d5)
            self.check('xadd32_self', {0: a}, flag_mask=0x8d5)
            self.check('lock_xadd32_m', {0: a}, mem_init={DATA + 0x100: b.to_bytes(4, 'little')}, flag_mask=0x8d5)
            self.check('xadd32_m_alias', {6: DATA + 0x100}, mem_init={DATA + 0x100: b.to_bytes(4, 'little')}, flag_mask=0x8d5)
            self.check('xadd16_rr', {0: a, 2: b}, flag_mask=0x8d5)
            self.check('xadd8_rr', {0: a, 2: b}, flag_mask=0x8d5)
        for acc, dst, src in [(5, 5, 99), (5, 6, 99), (0, 0, 0xffffffff), (0x80000000, 0x7fffffff, 42)]:
            self.check('cmpxchg32_rr', {0: acc, 1: src, 2: dst}, flag_mask=0x8d5)
            self.check('lock_cmpxchg32_m', {0: acc, 1: src}, mem_init={DATA + 0x100: dst.to_bytes(4, 'little')}, flag_mask=0x8d5)
            self.check('cmpxchg16_rr', {0: acc, 1: src, 2: dst}, flag_mask=0x8d5)
            self.check('cmpxchg8_rr', {0: acc, 1: src, 2: dst}, flag_mask=0x8d5)
        for v in (0, 1, 0x7fffffff, 0xffffffff):
            self.check('lock_inc32_m', flags=0x203, mem_init={DATA + 0x100: v.to_bytes(4, 'little')}, flag_mask=0x8d5)
            self.check('lock_dec32_m', flags=0x202, mem_init={DATA + 0x100: v.to_bytes(4, 'little')}, flag_mask=0x8d5)

    def test_flags_and_cwd(self):
        for fl in (0x202, 0x200ed5, 0x240ed7, 0x00000a55):
            self.check('pushfd', flags=fl | 0x200, flag_mask=0x240cd5)
            self.check('popfd', flags=0x202, mem_init={STACK: (fl | 0x200).to_bytes(4, 'little')}, flag_mask=0x240cd5)
        for ah in (0x00, 0xd5, 0xff, 0x45):
            self.check('sahf', {0: ah << 8}, flags=0xa02, flag_mask=0x8d5)
        for fl in (0x202, 0x2d7, 0xa45):
            self.check('lahf', {0: 0x12345678}, flags=fl, flag_mask=0x8d5)
        for ax in (0x0000, 0x7fff, 0x8000, 0xffff):
            self.check('cwd', {0: 0x12340000 | ax, 2: 0x56789abc}, flag_mask=0x8d5)

    def test_gen_blocks_fallthrough(self):
        # Straight-line block: bsf edx, eax; shld edx, ecx, 4; bswap edx; repz ret
        seq = bytes.fromhex('0fbcd00fa4ca040fcaf3c3')
        img = bytearray(64)
        img[0:len(seq)] = seq
        seen = {0: 3, 3: 4, 7: 2, 9: 2}
        with tempfile.TemporaryDirectory() as td:
            c_path = os.path.join(td, 'blk.c')
            so_path = os.path.join(td, 'blk.so')
            old = os.environ.get('GEN_BLOCKS')
            os.environ['GEN_BLOCKS'] = '1'
            try:
                gen32.emit(BASE, img, seen, c_path, 'step')
            finally:
                if old is None: os.environ.pop('GEN_BLOCKS', None)
                else: os.environ['GEN_BLOCKS'] = old
            subprocess.run(
                ['gcc', '-std=c99', '-O2', '-Wall', '-Wextra', '-Wno-misleading-indentation', '-Wno-implicit-fallthrough', '-Werror',
                 '-shared', '-fPIC', f'-DMASK={MEMSZ - 1:#x}u',
                 f'-I{os.path.join(ROOT, "recomp")}', c_path, '-o', so_path],
                check=True,
            )
            so = C.CDLL(so_path); so.step.argtypes = [C.POINTER(CPU)]
            mem = (C.c_uint8 * MEMSZ)()
            ret_addr = BASE + 0x30
            C.memmove(C.addressof(mem) + STACK, ret_addr.to_bytes(4, 'little'), 4)
            cpu = CPU()
            cpu.r[:] = [0x00010000, 0x12345678, 0, 0, STACK, 0, 0, 0]
            cpu.eip = BASE; cpu.flags = 0x202; cpu.mem = C.addressof(mem)
            self.assertEqual(so.step(C.byref(cpu)), 1)
            # bsf(0x10000)=16; shld(16, 0x12345678, 4)=0x101; bswap(0x101)=0x01010000; repz ret -> ret_addr
            self.assertEqual(cpu.r[2], 0x01010000)
            self.assertEqual(cpu.eip, ret_addr)
            self.assertEqual(cpu.r[4], STACK + 4)

    def test_gen_blocks_intra_chunk_loop(self):
        # Count set bits in EAX into ECX using bsf + btr + jne backward goto + repz ret:
        # 0x00: xor ecx, ecx           (31 c9)         len 2
        # 0x02: test eax, eax          (85 c0)         len 2
        # 0x04: je 0x11                (74 0b)         len 2 -> forward goto
        # 0x06: bsf edx, eax           (0f bc d0)      len 3
        # 0x09: btr eax, edx           (0f b3 d0)      len 3
        # 0x0c: inc ecx                (41)            len 1
        # 0x0d: test eax, eax          (85 c0)         len 2
        # 0x0f: jne 0x06               (75 f5)         len 2 -> backward goto
        # 0x11: repz ret               (f3 c3)         len 2
        seq = bytes.fromhex('31c985c0740b0fbcd00fb3d04185c075f5f3c3')
        img = bytearray(64)
        img[0:len(seq)] = seq
        seen = {0: 2, 2: 2, 4: 2, 6: 3, 9: 3, 12: 1, 13: 2, 15: 2, 17: 2}
        with tempfile.TemporaryDirectory() as td:
            c_path = os.path.join(td, 'loop.c')
            so_path = os.path.join(td, 'loop.so')
            old = os.environ.get('GEN_BLOCKS')
            os.environ['GEN_BLOCKS'] = '1'
            try:
                gen32.emit(BASE, img, seen, c_path, 'step')
            finally:
                if old is None: os.environ.pop('GEN_BLOCKS', None)
                else: os.environ['GEN_BLOCKS'] = old
            with open(c_path) as cf:
                src = cf.read()
            self.assertIn('goto L_', src)
            subprocess.run(
                ['gcc', '-std=c99', '-O2', '-Wall', '-Wextra', '-Wno-misleading-indentation', '-Wno-implicit-fallthrough', '-Werror',
                 '-shared', '-fPIC', f'-DMASK={MEMSZ - 1:#x}u',
                 f'-I{os.path.join(ROOT, "recomp")}', c_path, '-o', so_path],
                check=True,
            )
            so = C.CDLL(so_path); so.step.argtypes = [C.POINTER(CPU)]
            mem = (C.c_uint8 * MEMSZ)()
            ret_addr = BASE + 0x30
            for val in (0, 1, 0x80000001, 0xa5a55a5a, 0xffffffff):
                C.memmove(C.addressof(mem) + STACK, ret_addr.to_bytes(4, 'little'), 4)
                cpu = CPU()
                cpu.r[:] = [val, 0xdeadbeef, 0, 0, STACK, 0, 0, 0]
                cpu.eip = BASE; cpu.flags = 0x202; cpu.mem = C.addressof(mem)
                # Entire popcount loop executes in ONE single step() call!
                self.assertEqual(so.step(C.byref(cpu)), 1)
                self.assertEqual(cpu.r[1], bin(val).count('1'))
                self.assertEqual(cpu.r[0], 0)
                self.assertEqual(cpu.eip, ret_addr)
                self.assertEqual(cpu.r[4], STACK + 4)


if __name__ == '__main__':
    unittest.main()
