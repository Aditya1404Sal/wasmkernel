# Data disk template

`kwdata-1g.kwsparse.gz` is a 1 GiB ext4 file system, label `kwdata`, as gzipped kwsparse (3,716
bytes). The base's guest grows it online to `Config::data_disk_mib`.

Recipe: unkernel d972500 `kernel/build.sh datadisk` (lines 500-545) with `truncate -s 1G` in
place of `4G`: `mke2fs -q -F -t ext4 -b 4096 -L kwdata -U 6b776461-7461-4000-8000-000000000001
-m 0 -J size=8 -E hash_seed=6b776461-7461-4000-8000-000000000002,lazy_itable_init=0,lazy_journal_init=0,root_owner=0:0,orphan_file_size=32K`
with `kwdata-mke2fs.conf` as `MKE2FS_CONFIG`. It was made with mke2fs 1.47.2 (Android SDK
platform-tools) on macOS, then encoded with `kwsparse.mjs encode`.

SHA-256 of the `.gz`: `47ad36ccbd44e535d8e83389a7d6b86a4d6741fea0c0203552c8a71fd7453f2b`
