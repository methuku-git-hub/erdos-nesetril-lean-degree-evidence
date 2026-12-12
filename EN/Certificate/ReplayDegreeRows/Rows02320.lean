module

public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeDirect
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size4Part000
public import EN.Certificate.ReplayCatalogueKeys.Size5Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part001
public import EN.Certificate.ReplayCatalogueKeys.Size6Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part005
public import EN.Certificate.ReplayCatalogueKeys.Size6Part006
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows02320

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys0 : List PatternKey := [⟨4, 15, 0, 3, #[1, 0, 1, 1]⟩, ⟨4, 15, 0, 3, #[1, 1, 1, 0]⟩]

theorem keysOK0 : keys0.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size4.keys15.contains k) = true := by
  decide +kernel

def targetPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys0, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK0 k hk))⟩

def keys1 : List PatternKey := [⟨5, 31, 0, 4, #[0, 0, 1, 0, 1]⟩, ⟨5, 31, 0, 4, #[0, 0, 2, 0, 0]⟩, ⟨5, 31, 0, 4, #[0, 1, 1, 0, 0]⟩, ⟨5, 31, 0, 4, #[1, 0, 1, 0, 0]⟩]

theorem keysOK1 : keys1.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys31.contains k) = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK1 k hk))⟩

def keys2 : List PatternKey := [⟨5, 59, 0, 1, #[0, 1, 1, 0, 0]⟩, ⟨5, 59, 1, 4, #[0, 1, 0, 0, 1]⟩, ⟨5, 59, 1, 4, #[0, 1, 0, 1, 0]⟩, ⟨5, 59, 1, 4, #[0, 1, 1, 0, 0]⟩, ⟨5, 59, 1, 4, #[0, 2, 0, 0, 0]⟩, ⟨5, 59, 1, 4, #[1, 1, 0, 0, 0]⟩]

theorem keysOK2 : keys2.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys59.contains k) = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK2 k hk))⟩

def keys3 : List PatternKey := [⟨5, 63, 0, 4, #[1, 0, 1, 0, 0]⟩]

theorem keysOK3 : keys3.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys63.contains k) = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK3 k hk))⟩

def keys4 : List PatternKey := [⟨5, 185, 4, 7, #[0, 1, 0, 1, 0]⟩]

theorem keysOK4 : keys4.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys185.contains k) = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK4 k hk))⟩

def keys5 : List PatternKey := [⟨5, 187, 0, 4, #[1, 0, 1, 0, 0]⟩]

theorem keysOK5 : keys5.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys187.contains k) = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK5 k hk))⟩

def keys6 : List PatternKey := [⟨5, 191, 0, 4, #[1, 0, 1, 0, 0]⟩]

theorem keysOK6 : keys6.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys191.contains k) = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK6 k hk))⟩

def keys7 : List PatternKey := [⟨5, 207, 0, 6, #[1, 0, 0, 0, 1]⟩]

theorem keysOK7 : keys7.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys207.contains k) = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK7 k hk))⟩

def keys8 : List PatternKey := [⟨5, 221, 0, 3, #[0, 1, 0, 0, 1]⟩, ⟨5, 221, 3, 6, #[1, 1, 0, 0, 0]⟩]

theorem keysOK8 : keys8.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys221.contains k) = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK8 k hk))⟩

def keys9 : List PatternKey := [⟨5, 223, 0, 6, #[1, 0, 0, 0, 1]⟩, ⟨5, 223, 2, 7, #[1, 0, 1, 0, 0]⟩]

theorem keysOK9 : keys9.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys223.contains k) = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK9 k hk))⟩

def keys10 : List PatternKey := [⟨5, 254, 1, 7, #[1, 0, 0, 1, 0]⟩]

theorem keysOK10 : keys10.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys254.contains k) = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK10 k hk))⟩

def keys11 : List PatternKey := [⟨5, 255, 1, 7, #[1, 0, 0, 1, 0]⟩]

theorem keysOK11 : keys11.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys255.contains k) = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK11 k hk))⟩

def keys12 : List PatternKey := [⟨6, 63, 0, 5, #[0, 0, 1, 0, 0, 0]⟩]

theorem keysOK12 : keys12.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys63.contains k) = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys63_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK12 k hk))⟩

def keys13 : List PatternKey := [⟨6, 123, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 123, 1, 5, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 123, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 123, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 123, 1, 5, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK13 : keys13.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys123.contains k) = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys123_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK13 k hk))⟩

def keys14 : List PatternKey := [⟨6, 127, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 127, 1, 5, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK14 : keys14.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys127.contains k) = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys127_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK14 k hk))⟩

def keys15 : List PatternKey := [⟨6, 247, 1, 5, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK15 : keys15.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys247.contains k) = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys247_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK15 k hk))⟩

def keys16 : List PatternKey := [⟨6, 635, 0, 5, #[0, 0, 1, 0, 0, 0]⟩]

theorem keysOK16 : keys16.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys635.contains k) = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys635_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK16 k hk))⟩

def keys17 : List PatternKey := [⟨6, 639, 0, 5, #[0, 0, 1, 0, 0, 0]⟩]

theorem keysOK17 : keys17.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys639.contains k) = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys639_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK17 k hk))⟩

def keys18 : List PatternKey := [⟨6, 663, 1, 9, #[0, 0, 0, 1, 0, 0]⟩]

theorem keysOK18 : keys18.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys663.contains k) = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys663_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK18 k hk))⟩

def keys19 : List PatternKey := [⟨6, 671, 0, 7, #[0, 0, 0, 0, 1, 0]⟩]

theorem keysOK19 : keys19.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys671.contains k) = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys671_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK19 k hk))⟩

def keys20 : List PatternKey := [⟨6, 691, 0, 1, #[0, 0, 1, 0, 0, 0]⟩]

theorem keysOK20 : keys20.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys691.contains k) = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys691_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK20 k hk))⟩

def keys21 : List PatternKey := [⟨6, 694, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 694, 2, 9, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : keys21.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys694.contains k) = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK21 k hk))⟩

def keys22 : List PatternKey := [⟨6, 695, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 695, 1, 5, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : keys22.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys695.contains k) = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK22 k hk))⟩

def keys23 : List PatternKey := [⟨6, 701, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 701, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 701, 3, 7, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : keys23.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys701.contains k) = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK23 k hk))⟩

def keys24 : List PatternKey := [⟨6, 703, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 703, 2, 9, #[0, 0, 1, 0, 0, 0]⟩]

theorem keysOK24 : keys24.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys703.contains k) = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK24 k hk))⟩

def keys25 : List PatternKey := [⟨6, 759, 1, 5, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK25 : keys25.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys759.contains k) = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys759_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK25 k hk))⟩

def keys26 : List PatternKey := [⟨6, 761, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 761, 3, 7, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK26 : keys26.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys761.contains k) = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK26 k hk))⟩

def keys27 : List PatternKey := [⟨6, 763, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 763, 3, 7, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK27 : keys27.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys763.contains k) = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK27 k hk))⟩

def keys28 : List PatternKey := [⟨6, 766, 1, 9, #[0, 0, 0, 1, 0, 0]⟩]

theorem keysOK28 : keys28.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys766.contains k) = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK28 k hk))⟩

def keys29 : List PatternKey := [⟨6, 767, 1, 9, #[0, 0, 0, 1, 0, 0]⟩]

theorem keysOK29 : keys29.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys767.contains k) = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK29 k hk))⟩

def keys30 : List PatternKey := [⟨6, 926, 1, 9, #[0, 0, 0, 1, 0, 0]⟩]

theorem keysOK30 : keys30.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys926.contains k) = true := by
  decide +kernel

def targetPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys30, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys926_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK30 k hk))⟩

def keys31 : List PatternKey := [⟨6, 927, 1, 9, #[0, 0, 0, 1, 0, 0]⟩]

theorem keysOK31 : keys31.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys927.contains k) = true := by
  decide +kernel

def targetPart31 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys31, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK31 k hk))⟩

def keys32 : List PatternKey := [⟨6, 958, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 958, 2, 9, #[0, 0, 1, 0, 0, 0]⟩]

theorem keysOK32 : keys32.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys958.contains k) = true := by
  decide +kernel

def targetPart32 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys32, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK32 k hk))⟩

def keys33 : List PatternKey := [⟨6, 959, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 959, 2, 9, #[0, 0, 1, 0, 0, 0]⟩]

theorem keysOK33 : keys33.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys959.contains k) = true := by
  decide +kernel

def targetPart33 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys33, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK33 k hk))⟩

def keys34 : List PatternKey := [⟨6, 1022, 1, 9, #[0, 0, 0, 1, 0, 0]⟩]

theorem keysOK34 : keys34.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys1022.contains k) = true := by
  decide +kernel

def targetPart34 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys34, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys1022_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK34 k hk))⟩

def keys35 : List PatternKey := [⟨6, 1023, 1, 9, #[0, 0, 0, 1, 0, 0]⟩]

theorem keysOK35 : keys35.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys1023.contains k) = true := by
  decide +kernel

def targetPart35 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys35, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK35 k hk))⟩

def keys36 : List PatternKey := [⟨6, 1749, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 1749, 0, 6, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK36 : keys36.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys1749.contains k) = true := by
  decide +kernel

def targetPart36 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys36, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK36 k hk))⟩

def keys37 : List PatternKey := [⟨6, 1751, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 1751, 2, 6, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK37 : keys37.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys1751.contains k) = true := by
  decide +kernel

def targetPart37 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys37, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK37 k hk))⟩

def keys38 : List PatternKey := [⟨6, 1781, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 1781, 2, 6, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK38 : keys38.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys1781.contains k) = true := by
  decide +kernel

def targetPart38 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys38, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK38 k hk))⟩

def keys39 : List PatternKey := [⟨6, 1783, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 1783, 2, 6, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK39 : keys39.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys1783.contains k) = true := by
  decide +kernel

def targetPart39 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys39, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK39 k hk))⟩

def keys40 : List PatternKey := [⟨6, 1881, 4, 8, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK40 : keys40.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys1881.contains k) = true := by
  decide +kernel

def targetPart40 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys40, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK40 k hk))⟩

def keys41 : List PatternKey := [⟨6, 1883, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 1883, 3, 10, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK41 : keys41.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys1883.contains k) = true := by
  decide +kernel

def targetPart41 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys41, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK41 k hk))⟩

def keys42 : List PatternKey := [⟨6, 1915, 3, 10, #[0, 0, 1, 0, 0, 0]⟩]

theorem keysOK42 : keys42.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys1915.contains k) = true := by
  decide +kernel

def targetPart42 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys42, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys1915_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK42 k hk))⟩

def keys43 : List PatternKey := [⟨6, 1916, 6, 9, #[0, 0, 1, 0, 0, 0]⟩]

theorem keysOK43 : keys43.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys1916.contains k) = true := by
  decide +kernel

def targetPart43 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys43, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK43 k hk))⟩

def keys44 : List PatternKey := [⟨6, 1917, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 1917, 6, 9, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK44 : keys44.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys1917.contains k) = true := by
  decide +kernel

def targetPart44 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys44, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys1917_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK44 k hk))⟩

def keys45 : List PatternKey := [⟨6, 1919, 6, 9, #[0, 0, 1, 0, 0, 0]⟩]

theorem keysOK45 : keys45.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys1919.contains k) = true := by
  decide +kernel

def targetPart45 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys45, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys1919_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK45 k hk))⟩

def keys46 : List PatternKey := [⟨7, 251, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK46 : sharedTargetsOK_seven (251 : ActiveMask 5) keys46 = true := by
  decide +kernel

def targetPart46 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys46, sharedTargetsOK_seven_sound (251 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK46⟩

def keys47 : List PatternKey := [⟨7, 499, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK47 : sharedTargetsOK_seven (499 : ActiveMask 5) keys47 = true := by
  decide +kernel

def targetPart47 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys47, sharedTargetsOK_seven_sound (499 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK47⟩

def keys48 : List PatternKey := [⟨7, 503, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK48 : sharedTargetsOK_seven (503 : ActiveMask 5) keys48 = true := by
  decide +kernel

def targetPart48 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys48, sharedTargetsOK_seven_sound (503 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK48⟩

def keys49 : List PatternKey := [⟨7, 2419, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK49 : sharedTargetsOK_seven (2419 : ActiveMask 5) keys49 = true := by
  decide +kernel

def targetPart49 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys49, sharedTargetsOK_seven_sound (2419 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK49⟩

def keys50 : List PatternKey := [⟨7, 2422, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK50 : sharedTargetsOK_seven (2422 : ActiveMask 5) keys50 = true := by
  decide +kernel

def targetPart50 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys50, sharedTargetsOK_seven_sound (2422 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK50⟩

def keys51 : List PatternKey := [⟨7, 2423, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK51 : sharedTargetsOK_seven (2423 : ActiveMask 5) keys51 = true := by
  decide +kernel

def targetPart51 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys51, sharedTargetsOK_seven_sound (2423 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK51⟩

def keys52 : List PatternKey := [⟨7, 2429, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK52 : sharedTargetsOK_seven (2429 : ActiveMask 5) keys52 = true := by
  decide +kernel

def targetPart52 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys52, sharedTargetsOK_seven_sound (2429 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK52⟩

def keys53 : List PatternKey := [⟨7, 2547, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK53 : sharedTargetsOK_seven (2547 : ActiveMask 5) keys53 = true := by
  decide +kernel

def targetPart53 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys53, sharedTargetsOK_seven_sound (2547 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK53⟩

def keys54 : List PatternKey := [⟨7, 2551, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK54 : sharedTargetsOK_seven (2551 : ActiveMask 5) keys54 = true := by
  decide +kernel

def targetPart54 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys54, sharedTargetsOK_seven_sound (2551 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK54⟩

def keys55 : List PatternKey := [⟨7, 2553, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK55 : sharedTargetsOK_seven (2553 : ActiveMask 5) keys55 = true := by
  decide +kernel

def targetPart55 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys55, sharedTargetsOK_seven_sound (2553 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK55⟩

def keys56 : List PatternKey := [⟨7, 2555, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK56 : sharedTargetsOK_seven (2555 : ActiveMask 5) keys56 = true := by
  decide +kernel

def targetPart56 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys56, sharedTargetsOK_seven_sound (2555 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK56⟩

def keys57 : List PatternKey := [⟨7, 2863, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK57 : sharedTargetsOK_seven (2863 : ActiveMask 5) keys57 = true := by
  decide +kernel

def targetPart57 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys57, sharedTargetsOK_seven_sound (2863 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK57⟩

def keys58 : List PatternKey := [⟨7, 2925, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK58 : sharedTargetsOK_seven (2925 : ActiveMask 5) keys58 = true := by
  decide +kernel

def targetPart58 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys58, sharedTargetsOK_seven_sound (2925 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK58⟩

def keys59 : List PatternKey := [⟨7, 2927, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK59 : sharedTargetsOK_seven (2927 : ActiveMask 5) keys59 = true := by
  decide +kernel

def targetPart59 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys59, sharedTargetsOK_seven_sound (2927 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK59⟩

def keys60 : List PatternKey := [⟨7, 6581, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK60 : sharedTargetsOK_seven (6581 : ActiveMask 5) keys60 = true := by
  decide +kernel

def targetPart60 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys60, sharedTargetsOK_seven_sound (6581 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK60⟩

def keys61 : List PatternKey := [⟨7, 6583, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK61 : sharedTargetsOK_seven (6583 : ActiveMask 5) keys61 = true := by
  decide +kernel

def targetPart61 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys61, sharedTargetsOK_seven_sound (6583 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK61⟩

def keys62 : List PatternKey := [⟨7, 6645, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK62 : sharedTargetsOK_seven (6645 : ActiveMask 5) keys62 = true := by
  decide +kernel

def targetPart62 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys62, sharedTargetsOK_seven_sound (6645 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK62⟩

def keys63 : List PatternKey := [⟨7, 6647, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK63 : sharedTargetsOK_seven (6647 : ActiveMask 5) keys63 = true := by
  decide +kernel

def targetPart63 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys63, sharedTargetsOK_seven_sound (6647 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK63⟩

def keys64 : List PatternKey := [⟨7, 6829, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK64 : sharedTargetsOK_seven (6829 : ActiveMask 5) keys64 = true := by
  decide +kernel

def targetPart64 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys64, sharedTargetsOK_seven_sound (6829 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK64⟩

def keys65 : List PatternKey := [⟨7, 6831, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK65 : sharedTargetsOK_seven (6831 : ActiveMask 5) keys65 = true := by
  decide +kernel

def targetPart65 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys65, sharedTargetsOK_seven_sound (6831 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK65⟩

def keys66 : List PatternKey := [⟨7, 6841, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK66 : sharedTargetsOK_seven (6841 : ActiveMask 5) keys66 = true := by
  decide +kernel

def targetPart66 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys66, sharedTargetsOK_seven_sound (6841 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK66⟩

def keys67 : List PatternKey := [⟨7, 6843, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK67 : sharedTargetsOK_seven (6843 : ActiveMask 5) keys67 = true := by
  decide +kernel

def targetPart67 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys67, sharedTargetsOK_seven_sound (6843 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK67⟩

def keys68 : List PatternKey := [⟨7, 6893, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK68 : sharedTargetsOK_seven (6893 : ActiveMask 5) keys68 = true := by
  decide +kernel

def targetPart68 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys68, sharedTargetsOK_seven_sound (6893 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK68⟩

def keys69 : List PatternKey := [⟨7, 6895, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK69 : sharedTargetsOK_seven (6895 : ActiveMask 5) keys69 = true := by
  decide +kernel

def targetPart69 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys69, sharedTargetsOK_seven_sound (6895 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK69⟩

def keys70 : List PatternKey := [⟨7, 6905, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK70 : sharedTargetsOK_seven (6905 : ActiveMask 5) keys70 = true := by
  decide +kernel

def targetPart70 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys70, sharedTargetsOK_seven_sound (6905 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK70⟩

def keys71 : List PatternKey := [⟨7, 6907, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK71 : sharedTargetsOK_seven (6907 : ActiveMask 5) keys71 = true := by
  decide +kernel

def targetPart71 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys71, sharedTargetsOK_seven_sound (6907 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK71⟩

def keys72 : List PatternKey := [⟨7, 7091, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK72 : sharedTargetsOK_seven (7091 : ActiveMask 5) keys72 = true := by
  decide +kernel

def targetPart72 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys72, sharedTargetsOK_seven_sound (7091 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK72⟩

def keys73 : List PatternKey := [⟨7, 7094, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK73 : sharedTargetsOK_seven (7094 : ActiveMask 5) keys73 = true := by
  decide +kernel

def targetPart73 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys73, sharedTargetsOK_seven_sound (7094 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK73⟩

def keys74 : List PatternKey := [⟨7, 7095, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK74 : sharedTargetsOK_seven (7095 : ActiveMask 5) keys74 = true := by
  decide +kernel

def targetPart74 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys74, sharedTargetsOK_seven_sound (7095 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK74⟩

def keys75 : List PatternKey := [⟨7, 7153, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK75 : sharedTargetsOK_seven (7153 : ActiveMask 5) keys75 = true := by
  decide +kernel

def targetPart75 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys75, sharedTargetsOK_seven_sound (7153 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK75⟩

def keys76 : List PatternKey := [⟨7, 7155, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK76 : sharedTargetsOK_seven (7155 : ActiveMask 5) keys76 = true := by
  decide +kernel

def targetPart76 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys76, sharedTargetsOK_seven_sound (7155 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK76⟩

def keys77 : List PatternKey := [⟨7, 7158, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK77 : sharedTargetsOK_seven (7158 : ActiveMask 5) keys77 = true := by
  decide +kernel

def targetPart77 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys77, sharedTargetsOK_seven_sound (7158 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK77⟩

def keys78 : List PatternKey := [⟨7, 7159, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK78 : sharedTargetsOK_seven (7159 : ActiveMask 5) keys78 = true := by
  decide +kernel

def targetPart78 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys78, sharedTargetsOK_seven_sound (7159 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK78⟩

def keys79 : List PatternKey := [⟨7, 7862, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK79 : sharedTargetsOK_seven (7862 : ActiveMask 5) keys79 = true := by
  decide +kernel

def targetPart79 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys79, sharedTargetsOK_seven_sound (7862 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK79⟩

def keys80 : List PatternKey := [⟨7, 7863, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK80 : sharedTargetsOK_seven (7863 : ActiveMask 5) keys80 = true := by
  decide +kernel

def targetPart80 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys80, sharedTargetsOK_seven_sound (7863 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK80⟩

def keys81 : List PatternKey := [⟨7, 7866, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK81 : sharedTargetsOK_seven (7866 : ActiveMask 5) keys81 = true := by
  decide +kernel

def targetPart81 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys81, sharedTargetsOK_seven_sound (7866 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK81⟩

def keys82 : List PatternKey := [⟨7, 7867, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK82 : sharedTargetsOK_seven (7867 : ActiveMask 5) keys82 = true := by
  decide +kernel

def targetPart82 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys82, sharedTargetsOK_seven_sound (7867 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK82⟩

def keys83 : List PatternKey := [⟨7, 7926, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK83 : sharedTargetsOK_seven (7926 : ActiveMask 5) keys83 = true := by
  decide +kernel

def targetPart83 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys83, sharedTargetsOK_seven_sound (7926 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK83⟩

def keys84 : List PatternKey := [⟨7, 7927, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK84 : sharedTargetsOK_seven (7927 : ActiveMask 5) keys84 = true := by
  decide +kernel

def targetPart84 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys84, sharedTargetsOK_seven_sound (7927 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK84⟩

def keys85 : List PatternKey := [⟨7, 7930, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK85 : sharedTargetsOK_seven (7930 : ActiveMask 5) keys85 = true := by
  decide +kernel

def targetPart85 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys85, sharedTargetsOK_seven_sound (7930 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK85⟩

def keys86 : List PatternKey := [⟨7, 7931, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK86 : sharedTargetsOK_seven (7931 : ActiveMask 5) keys86 = true := by
  decide +kernel

def targetPart86 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys86, sharedTargetsOK_seven_sound (7931 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK86⟩

def keys87 : List PatternKey := [⟨7, 7932, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK87 : sharedTargetsOK_seven (7932 : ActiveMask 5) keys87 = true := by
  decide +kernel

def targetPart87 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys87, sharedTargetsOK_seven_sound (7932 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK87⟩

def keys88 : List PatternKey := [⟨7, 7933, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK88 : sharedTargetsOK_seven (7933 : ActiveMask 5) keys88 = true := by
  decide +kernel

def targetPart88 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys88, sharedTargetsOK_seven_sound (7933 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK88⟩

def keys89 : List PatternKey := [⟨7, 7934, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK89 : sharedTargetsOK_seven (7934 : ActiveMask 5) keys89 = true := by
  decide +kernel

def targetPart89 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys89, sharedTargetsOK_seven_sound (7934 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK89⟩

def keys90 : List PatternKey := [⟨7, 7935, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK90 : sharedTargetsOK_seven (7935 : ActiveMask 5) keys90 = true := by
  decide +kernel

def targetPart90 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys90, sharedTargetsOK_seven_sound (7935 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK90⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨4, 15, 0, 3, #[1, 0, 1, 1]⟩, targetPart0.property _ (by decide +kernel)⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨4, 15, 0, 3, #[1, 1, 1, 0]⟩, targetPart0.property _ (by decide +kernel)⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨5, 31, 0, 4, #[0, 0, 1, 0, 1]⟩, targetPart1.property _ (by decide +kernel)⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨5, 31, 0, 4, #[0, 0, 2, 0, 0]⟩, targetPart1.property _ (by decide +kernel)⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨5, 31, 0, 4, #[0, 1, 1, 0, 0]⟩, targetPart1.property _ (by decide +kernel)⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨5, 31, 0, 4, #[1, 0, 1, 0, 0]⟩, targetPart1.property _ (by decide +kernel)⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨5, 59, 0, 1, #[0, 1, 1, 0, 0]⟩, targetPart2.property _ (by decide +kernel)⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨5, 59, 1, 4, #[0, 1, 0, 0, 1]⟩, targetPart2.property _ (by decide +kernel)⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨5, 59, 1, 4, #[0, 1, 0, 1, 0]⟩, targetPart2.property _ (by decide +kernel)⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨5, 59, 1, 4, #[0, 1, 1, 0, 0]⟩, targetPart2.property _ (by decide +kernel)⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨5, 59, 1, 4, #[0, 2, 0, 0, 0]⟩, targetPart2.property _ (by decide +kernel)⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨5, 59, 1, 4, #[1, 1, 0, 0, 0]⟩, targetPart2.property _ (by decide +kernel)⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨5, 63, 0, 4, #[1, 0, 1, 0, 0]⟩, targetPart3.property _ (by decide +kernel)⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨5, 185, 4, 7, #[0, 1, 0, 1, 0]⟩, targetPart4.property _ (by decide +kernel)⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨5, 187, 0, 4, #[1, 0, 1, 0, 0]⟩, targetPart5.property _ (by decide +kernel)⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨5, 191, 0, 4, #[1, 0, 1, 0, 0]⟩, targetPart6.property _ (by decide +kernel)⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨5, 207, 0, 6, #[1, 0, 0, 0, 1]⟩, targetPart7.property _ (by decide +kernel)⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨5, 221, 0, 3, #[0, 1, 0, 0, 1]⟩, targetPart8.property _ (by decide +kernel)⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨5, 221, 3, 6, #[1, 1, 0, 0, 0]⟩, targetPart8.property _ (by decide +kernel)⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨5, 223, 0, 6, #[1, 0, 0, 0, 1]⟩, targetPart9.property _ (by decide +kernel)⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨5, 223, 2, 7, #[1, 0, 1, 0, 0]⟩, targetPart9.property _ (by decide +kernel)⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨5, 254, 1, 7, #[1, 0, 0, 1, 0]⟩, targetPart10.property _ (by decide +kernel)⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨5, 255, 1, 7, #[1, 0, 0, 1, 0]⟩, targetPart11.property _ (by decide +kernel)⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨6, 63, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, targetPart12.property _ (by decide +kernel)⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨6, 123, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, targetPart13.property _ (by decide +kernel)⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨6, 123, 1, 5, #[0, 0, 0, 1, 0, 0]⟩, targetPart13.property _ (by decide +kernel)⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨6, 123, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, targetPart13.property _ (by decide +kernel)⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨6, 123, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, targetPart13.property _ (by decide +kernel)⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨6, 123, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, targetPart13.property _ (by decide +kernel)⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨6, 127, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, targetPart14.property _ (by decide +kernel)⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨6, 127, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, targetPart14.property _ (by decide +kernel)⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨6, 247, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, targetPart15.property _ (by decide +kernel)⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨6, 635, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, targetPart16.property _ (by decide +kernel)⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨6, 639, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, targetPart17.property _ (by decide +kernel)⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨6, 663, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, targetPart18.property _ (by decide +kernel)⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨6, 671, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, targetPart19.property _ (by decide +kernel)⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨6, 691, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, targetPart20.property _ (by decide +kernel)⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨6, 694, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, targetPart21.property _ (by decide +kernel)⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨6, 694, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, targetPart21.property _ (by decide +kernel)⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨6, 695, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, targetPart22.property _ (by decide +kernel)⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨6, 695, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, targetPart22.property _ (by decide +kernel)⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨6, 701, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, targetPart23.property _ (by decide +kernel)⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨6, 701, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, targetPart23.property _ (by decide +kernel)⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨6, 701, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, targetPart23.property _ (by decide +kernel)⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨6, 703, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, targetPart24.property _ (by decide +kernel)⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨6, 703, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, targetPart24.property _ (by decide +kernel)⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨6, 759, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, targetPart25.property _ (by decide +kernel)⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨6, 761, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, targetPart26.property _ (by decide +kernel)⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨6, 761, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, targetPart26.property _ (by decide +kernel)⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨6, 763, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, targetPart27.property _ (by decide +kernel)⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨6, 763, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, targetPart27.property _ (by decide +kernel)⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨6, 766, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, targetPart28.property _ (by decide +kernel)⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨6, 767, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, targetPart29.property _ (by decide +kernel)⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨6, 926, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, targetPart30.property _ (by decide +kernel)⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨6, 927, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, targetPart31.property _ (by decide +kernel)⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨6, 958, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, targetPart32.property _ (by decide +kernel)⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨6, 958, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, targetPart32.property _ (by decide +kernel)⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨6, 959, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, targetPart33.property _ (by decide +kernel)⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨6, 959, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, targetPart33.property _ (by decide +kernel)⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨6, 1022, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, targetPart34.property _ (by decide +kernel)⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨6, 1023, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, targetPart35.property _ (by decide +kernel)⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨6, 1749, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, targetPart36.property _ (by decide +kernel)⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨6, 1749, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, targetPart36.property _ (by decide +kernel)⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨6, 1751, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, targetPart37.property _ (by decide +kernel)⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨6, 1751, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, targetPart37.property _ (by decide +kernel)⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨6, 1781, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, targetPart38.property _ (by decide +kernel)⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨6, 1781, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, targetPart38.property _ (by decide +kernel)⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨6, 1783, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, targetPart39.property _ (by decide +kernel)⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨6, 1783, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, targetPart39.property _ (by decide +kernel)⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨6, 1881, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, targetPart40.property _ (by decide +kernel)⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨6, 1883, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, targetPart41.property _ (by decide +kernel)⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨6, 1883, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, targetPart41.property _ (by decide +kernel)⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨6, 1915, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, targetPart42.property _ (by decide +kernel)⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨6, 1916, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, targetPart43.property _ (by decide +kernel)⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨6, 1917, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, targetPart44.property _ (by decide +kernel)⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨6, 1917, 6, 9, #[0, 1, 0, 0, 0, 0]⟩, targetPart44.property _ (by decide +kernel)⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨6, 1919, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, targetPart45.property _ (by decide +kernel)⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 251, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _ (by decide +kernel)⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 499, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _ (by decide +kernel)⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 503, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _ (by decide +kernel)⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 2419, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _ (by decide +kernel)⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 2422, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _ (by decide +kernel)⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 2423, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _ (by decide +kernel)⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 2429, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart52.property _ (by decide +kernel)⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 2547, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart53.property _ (by decide +kernel)⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 2551, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart54.property _ (by decide +kernel)⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 2553, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart55.property _ (by decide +kernel)⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 2555, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart56.property _ (by decide +kernel)⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 2863, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart57.property _ (by decide +kernel)⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 2925, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart58.property _ (by decide +kernel)⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 2927, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart59.property _ (by decide +kernel)⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 6581, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart60.property _ (by decide +kernel)⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 6583, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart61.property _ (by decide +kernel)⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 6645, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart62.property _ (by decide +kernel)⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 6647, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart63.property _ (by decide +kernel)⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 6829, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart64.property _ (by decide +kernel)⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 6831, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart65.property _ (by decide +kernel)⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 6841, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart66.property _ (by decide +kernel)⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 6843, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart67.property _ (by decide +kernel)⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 6893, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart68.property _ (by decide +kernel)⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 6895, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart69.property _ (by decide +kernel)⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 6905, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart70.property _ (by decide +kernel)⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 6907, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart71.property _ (by decide +kernel)⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 7091, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart72.property _ (by decide +kernel)⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 7094, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart73.property _ (by decide +kernel)⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 7095, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart74.property _ (by decide +kernel)⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 7153, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart75.property _ (by decide +kernel)⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 7155, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart76.property _ (by decide +kernel)⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 7158, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart77.property _ (by decide +kernel)⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 7159, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart78.property _ (by decide +kernel)⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨7, 7862, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart79.property _ (by decide +kernel)⟩

def target111 : VerifiedReplayKey :=
  ⟨⟨7, 7863, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart80.property _ (by decide +kernel)⟩

def target112 : VerifiedReplayKey :=
  ⟨⟨7, 7866, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart81.property _ (by decide +kernel)⟩

def target113 : VerifiedReplayKey :=
  ⟨⟨7, 7867, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart82.property _ (by decide +kernel)⟩

def target114 : VerifiedReplayKey :=
  ⟨⟨7, 7926, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart83.property _ (by decide +kernel)⟩

def target115 : VerifiedReplayKey :=
  ⟨⟨7, 7927, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart84.property _ (by decide +kernel)⟩

def target116 : VerifiedReplayKey :=
  ⟨⟨7, 7930, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart85.property _ (by decide +kernel)⟩

def target117 : VerifiedReplayKey :=
  ⟨⟨7, 7931, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart86.property _ (by decide +kernel)⟩

def target118 : VerifiedReplayKey :=
  ⟨⟨7, 7932, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart87.property _ (by decide +kernel)⟩

def target119 : VerifiedReplayKey :=
  ⟨⟨7, 7933, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart88.property _ (by decide +kernel)⟩

def target120 : VerifiedReplayKey :=
  ⟨⟨7, 7934, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart89.property _ (by decide +kernel)⟩

def target121 : VerifiedReplayKey :=
  ⟨⟨7, 7935, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart90.property _ (by decide +kernel)⟩

def pattern0 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (1, 2), #[1, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-1377197) 67108864, #[(⟨4, 15, 0, 3, #[1, 0, 1, 0]⟩, 1), (⟨4, 15, 0, 3, #[1, 1, 1, 0]⟩, -1), (⟨5, 59, 0, 1, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 63, 0, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 0, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 191, 0, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 0, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 223, 0, 6, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 7, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 7, #[1, 0, 0, 1, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × ReplayPermutation) := [(target1, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (target6, ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩), (target12, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (target14, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (target15, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (target17, ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩), (target19, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (target21, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (target22, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowDirectOK pattern0 sizeOK0 1 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (1, 2), #[1, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (14401) 67108864, #[(⟨4, 15, 0, 3, #[1, 0, 1, 0]⟩, 1), (⟨4, 15, 0, 3, #[1, 0, 1, 1]⟩, -1), (⟨5, 185, 4, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 207, 0, 6, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 3, 6, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 7, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 0, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 223, 0, 6, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 7, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 7, #[1, 0, 0, 1, 0]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × ReplayPermutation) := [(target0, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (target13, ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩), (target16, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩), (target17, ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩), (target19, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (target18, ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩), (target20, ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩), (target21, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (target22, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowDirectOK pattern1 sizeOK1 3 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-303035) 67108864, #[(⟨5, 59, 1, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 59, 1, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 123, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 247, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × ReplayPermutation) := [(target10, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (target28, ⟨#[1, 0, 2, 4, 3, 5], #[1, 0, 2, 4, 3, 5]⟩), (target31, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (target40, ⟨#[1, 0, 2, 5, 4, 3], #[1, 0, 2, 5, 4, 3]⟩), (target46, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (target47, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (target49, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (target65, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (target67, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (target43, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (target50, ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩), (target64, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (target68, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (target71, ⟨#[2, 0, 4, 5, 3, 1], #[1, 5, 0, 4, 2, 3]⟩), (target72, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (target75, ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩), (target76, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowDirectOK pattern2 sizeOK2 1 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (505993) 33554432, #[(⟨5, 59, 1, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 59, 1, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 123, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 247, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × ReplayPermutation) := [(target11, ⟨#[1, 0, 2, 4, 3], #[1, 0, 2, 4, 3]⟩), (target27, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (target31, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (target39, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (target46, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (target42, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (target49, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (target63, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (target67, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (target48, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (target50, ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩), (target66, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (target68, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (target70, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (target72, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (target74, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (target76, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowDirectOK pattern3 sizeOK3 0 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-61505) 16777216, #[(⟨5, 59, 1, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 59, 1, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 691, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 695, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × ReplayPermutation) := [(target9, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (target36, ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩), (target39, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (target40, ⟨#[1, 0, 2, 5, 4, 3], #[1, 0, 2, 5, 4, 3]⟩), (target46, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (target61, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (target63, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (target65, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (target67, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (target62, ⟨#[3, 0, 1, 5, 2, 4], #[1, 2, 4, 0, 5, 3]⟩), (target66, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (target64, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (target68, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (target73, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (target74, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (target75, ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩), (target76, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowDirectOK pattern4 sizeOK4 2 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-2379383) 67108864, #[(⟨5, 59, 1, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 59, 1, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 694, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × ReplayPermutation) := [(target7, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (target38, ⟨#[2, 0, 3, 5, 1, 4], #[1, 4, 0, 2, 5, 3]⟩), (target48, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (target43, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (target50, ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩), (target62, ⟨#[3, 0, 1, 5, 2, 4], #[1, 2, 4, 0, 5, 3]⟩), (target66, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (target64, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (target68, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (target69, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (target70, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (target71, ⟨#[2, 0, 4, 5, 3, 1], #[1, 5, 0, 4, 2, 3]⟩), (target72, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (target73, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (target74, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (target75, ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩), (target76, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowDirectOK pattern5 sizeOK5 4 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-201933) 33554432, #[(⟨5, 59, 1, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 59, 1, 4, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 694, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 761, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × ReplayPermutation) := [(target8, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (target37, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (target42, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (target47, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (target49, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (target61, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (target63, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (target65, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (target67, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (target69, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (target70, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (target71, ⟨#[2, 0, 4, 5, 3, 1], #[1, 5, 0, 4, 2, 3]⟩), (target72, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (target73, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (target74, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (target75, ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩), (target76, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowDirectOK pattern6 sizeOK6 3 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  replayPatternAt 3 ⟨31, (0, 1), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (-59679) 16777216, #[(⟨5, 31, 0, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 31, 0, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 63, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 127, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 639, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 703, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 703, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 767, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 927, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1023, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × ReplayPermutation) := [(target5, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (target23, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (target29, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (target30, ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩), (target33, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (target35, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (target44, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (target45, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (target52, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (target35, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (target44, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (target45, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (target52, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (target54, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (target57, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (target58, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (target60, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowDirectOK pattern7 sizeOK7 0 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 3 ⟨31, (0, 1), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (-504211) 67108864, #[(⟨5, 31, 0, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 31, 0, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 123, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 639, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 703, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 766, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 767, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 958, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1023, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × ReplayPermutation) := [(target3, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (target27, ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩), (target30, ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩), (target32, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (target33, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (target42, ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩), (target45, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (target51, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (target52, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (target42, ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩), (target45, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (target51, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (target52, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (target56, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (target58, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (target59, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (target60, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowDirectOK pattern8 sizeOK8 2 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  replayPatternAt 3 ⟨31, (0, 1), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (1473793) 67108864, #[(⟨5, 31, 0, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 31, 0, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 123, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 127, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 635, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 639, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 703, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 766, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 767, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 958, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1022, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1023, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × ReplayPermutation) := [(target4, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (target24, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (target29, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (target32, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (target33, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (target41, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (target44, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (target51, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (target52, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (target41, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (target44, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (target51, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (target52, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (target55, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (target57, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (target59, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (target60, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowDirectOK pattern9 sizeOK9 1 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 3 ⟨31, (0, 1), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (8475) 4194304, #[(⟨5, 31, 0, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 31, 0, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 663, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 671, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 703, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 766, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 767, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 926, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 927, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1022, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1023, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × ReplayPermutation) := [(target2, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (target34, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (target35, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (target41, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (target44, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (target42, ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩), (target45, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (target51, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (target52, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (target53, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (target54, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (target55, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (target57, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (target56, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (target58, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (target59, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (target60, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowDirectOK pattern10 sizeOK10 3 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK10)

def row11 : WeightedRow := ⟨mkRat (8475) 4194304, #[(⟨5, 31, 0, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 31, 0, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 663, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 671, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 703, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 766, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 767, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 926, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 927, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1022, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1023, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

def pattern12 : Pattern :=
  replayPatternAt 4 ⟨123, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (-725113) 67108864, #[(⟨6, 123, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 251, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 503, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2927, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6831, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6895, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6843, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6907, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7095, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7153, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × ReplayPermutation) := [(target28, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (target77, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩), (target79, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (target82, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (target85, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (target83, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (target87, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (target92, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (target94, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (target88, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (target90, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (target96, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (target100, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (target98, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (target102, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (target105, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (target109, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (target88, ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩), (target90, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (target96, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (target100, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (target98, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (target102, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (target105, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (target109, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (target106, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (target107, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (target111, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (target115, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (target113, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (target117, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (target119, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (target121, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowDirectOK pattern12 sizeOK12 0 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  replayPatternAt 4 ⟨123, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-97305) 67108864, #[(⟨6, 123, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 499, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 503, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2553, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2927, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6893, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6895, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6905, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6907, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7158, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7091, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × ReplayPermutation) := [(target27, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (target78, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (target79, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (target84, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (target85, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (target86, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (target87, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (target93, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (target94, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (target89, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (target90, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (target99, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (target100, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (target101, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (target102, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (target108, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (target109, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (target89, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (target90, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (target99, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (target100, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (target101, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (target102, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (target108, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (target109, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (target103, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (target107, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (target114, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (target115, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (target116, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (target117, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (target120, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (target121, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowDirectOK pattern13 sizeOK13 1 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 4 ⟨123, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (567905) 67108864, #[(⟨6, 123, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2419, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6581, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6831, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6893, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6895, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7094, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7095, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7158, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7862, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × ReplayPermutation) := [(target26, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (target80, ⟨#[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1, 3, 6, 4, 5]⟩), (target82, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (target84, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (target85, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (target91, ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩), (target92, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (target93, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (target94, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (target95, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (target96, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (target99, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (target100, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (target104, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (target105, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (target108, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (target109, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (target95, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (target96, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (target99, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (target100, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (target104, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (target105, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (target108, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (target109, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (target110, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (target111, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (target114, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (target115, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (target118, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (target119, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (target120, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (target121, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowDirectOK pattern14 sizeOK14 2 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 4 ⟨123, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (82703) 33554432, #[(⟨6, 123, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 1, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2422, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2553, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6581, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6843, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6905, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6907, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7094, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7095, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7158, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7866, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × ReplayPermutation) := [(target25, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (target81, ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩), (target83, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (target86, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (target87, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (target91, ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩), (target92, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (target93, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (target94, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (target97, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (target98, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (target101, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (target102, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (target104, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (target105, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (target108, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (target109, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (target97, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (target98, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (target101, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (target102, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (target104, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (target105, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (target108, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (target109, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (target112, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (target113, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (target116, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (target117, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (target118, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (target119, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (target120, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (target121, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowDirectOK pattern15 sizeOK15 3 witnesses15 row15 = true := by
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 3 row15
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK15)

def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15]

theorem verifiedRows {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ∀ row ∈ rows, evaluate (rowTable row.terms) (fun K => tK K H w D) = 0 := by
  intro row hr
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowOK0 H w D hD
  · exact rowOK1 H w D hD
  · exact rowOK2 H w D hD
  · exact rowOK3 H w D hD
  · exact rowOK4 H w D hD
  · exact rowOK5 H w D hD
  · exact rowOK6 H w D hD
  · exact rowOK7 H w D hD
  · exact rowOK8 H w D hD
  · exact rowOK9 H w D hD
  · exact rowOK10 H w D hD
  · exact rowOK11 H w D hD
  · exact rowOK12 H w D hD
  · exact rowOK13 H w D hD
  · exact rowOK14 H w D hD
  · exact rowOK15 H w D hD

theorem terms_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ((rows.map degreeReplayTerms).map fun (q, l) =>
      (q : ℝ) * evaluate (replayTermsTable l) (fun K => tK K H w D)).sum = 0 :=
  degreeReplayTerms_zero H w D rows (verifiedRows H w D hD)

end EN.Certificate.ReplayDegreeRows.Rows02320
