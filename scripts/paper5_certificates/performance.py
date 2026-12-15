"""Restrict a Windows computation and its descendants to performance cores.

Uses Windows CPU set efficiency classes, while honoring the caller's affinity.
Only the launcher changes its own mask. A single homogeneous class is left
unchanged. No affinity is inferred from the logical processor numbering.
"""
import os
import sys


def pin():
    if os.name != 'nt':
        return
    import ctypes as c
    import struct
    api = c.WinDLL('kernel32', use_last_error=True)
    proc = c.c_void_p(-1)
    allowed = c.c_size_t()
    system = c.c_size_t()
    if not api.GetProcessAffinityMask(proc, c.byref(allowed), c.byref(system)):
        raise c.WinError(c.get_last_error())
    n = c.c_ulong()
    api.GetSystemCpuSetInformation(None, 0, c.byref(n), None, 0)
    if not n.value:
        raise c.WinError(c.get_last_error())
    buf = c.create_string_buffer(n.value)
    if not api.GetSystemCpuSetInformation(buf, n.value, c.byref(n), None, 0):
        raise c.WinError(c.get_last_error())
    i = 0
    cpus = {}
    while i < n.value:
        size, kind = struct.unpack_from('<II', buf, i)
        if size < 8 or i + size > n.value:
            raise RuntimeError('Unexpected Windows CPU set data')
        if kind == 0:
            group, logical, efficiency = struct.unpack_from('<HB3xB', buf, i + 12)
            if group:
                raise RuntimeError('Use a single Windows processor group')
            cpus[logical] = efficiency
        i += size
    if not cpus:
        raise RuntimeError('No processor data returned')
    top = max(cpus.values())
    mask = sum(1 << i for i in cpus if cpus[i] == top) & allowed.value
    if not mask:
        raise RuntimeError('No performance processor in current affinity')
    if not api.SetProcessAffinityMask(proc, c.c_size_t(mask)):
        raise c.WinError(c.get_last_error())
    if not api.GetProcessAffinityMask(proc, c.byref(allowed), c.byref(system)):
        raise c.WinError(c.get_last_error())
    if allowed.value != mask:
        raise RuntimeError('Could not confirm performance processor affinity')
    print('Windows logical processors', sorted(i for i in cpus if mask & (1 << i)), flush=True)


if __name__ == '__main__':
    import subprocess
    pin()
    if sys.argv[1:]:
        raise SystemExit(subprocess.call(sys.argv[1:]))

