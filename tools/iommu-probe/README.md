# Does QEMU's IOMMU stop a disk?

Yes, on the Mac's own cores (hvf) and emulated (tcg), with QEMU 11.1.4 on 2026-12-27.
`probe.rs` reads a sector with a virtio disk that is behind an SMMUv3, Arm's IOMMU:

| IOMMU | What arrives |
|---|---|
| off | the sector |
| blocks every device | nothing, and the request never finishes |
| maps the queue and a buffer, at other addresses | the sector |
| the same, but the request names a page that is not mapped | nothing |
| after the buffer has been taken back | nothing |

- It accepts page tables in the same format as the processor's (stage 1).
- In the last two cases the disk still reports success. So a driver cannot conclude
  from that that the data has arrived.
- Real devices must wait until the IOMMU has forgotten old translations: commands
  TLBI and SYNC, as in `new_config`.
- With `-accel tcg`, PCI is at another address, unless one adds `highmem-ecam=off`.

To run it, call `probe::run()` at the start of `kmain` in a copy of the kernel. Options:

    -machine virt,gic-version=3,iommu=smmuv3 -net none
    -drive if=none,id=d,format=raw,file=disk.img
    -device virtio-blk-pci,drive=d,disable-legacy=on,iommu_platform=on
