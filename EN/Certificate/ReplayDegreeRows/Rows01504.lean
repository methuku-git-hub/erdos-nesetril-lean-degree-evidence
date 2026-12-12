module

public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplaySevenTargets
public import EN.Certificate.ReplayDegreeDirect
public import EN.Certificate.ReplayMin.Minimum3
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size4Part000
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part000
public import EN.Certificate.ReplayCatalogueKeys.Size5Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part001
public import EN.Certificate.ReplayCatalogueKeys.Size6Part002
public import EN.Certificate.ReplayCatalogueKeys.Size6Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part005
public import EN.Certificate.ReplayCatalogueKeys.Size6Part006
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows01504

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys0 : List PatternKey := [⟨3, 3, 0, 1, #[2, 0, 2]⟩, ⟨3, 3, 0, 1, #[2, 1, 1]⟩, ⟨3, 3, 0, 1, #[3, 0, 1]⟩]

theorem keysOK0 : canonicalTargetsOK (3 : ActiveMask 1) keys0 = true := by
  decide +kernel

def targetPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys0, canonicalTargetsOK_sound (3 : ActiveMask 1)
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) _ keysOK0⟩

def keys1 : List PatternKey := [⟨4, 7, 0, 1, #[1, 0, 1, 1]⟩, ⟨4, 7, 0, 1, #[1, 0, 2, 0]⟩, ⟨4, 7, 0, 1, #[1, 1, 1, 0]⟩, ⟨4, 7, 0, 1, #[2, 0, 1, 0]⟩]

theorem keysOK1 : keys1.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size4.keys7.contains k) = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size4.keys7_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK1 k hk))⟩

def keys2 : List PatternKey := [⟨4, 13, 0, 2, #[2, 0, 0, 1]⟩, ⟨4, 13, 0, 2, #[2, 0, 1, 0]⟩, ⟨4, 13, 0, 2, #[2, 1, 0, 0]⟩, ⟨4, 13, 0, 2, #[3, 0, 0, 0]⟩]

theorem keysOK2 : keys2.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size4.keys13.contains k) = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK2 k hk))⟩

def keys3 : List PatternKey := [⟨4, 15, 0, 2, #[2, 0, 0, 1]⟩, ⟨4, 15, 0, 2, #[2, 1, 0, 0]⟩]

theorem keysOK3 : keys3.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size4.keys15.contains k) = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK3 k hk))⟩

def keys4 : List PatternKey := [⟨4, 30, 1, 2, #[2, 0, 0, 1]⟩]

theorem keysOK4 : keys4.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size4.keys30.contains k) = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size4.keys30_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK4 k hk))⟩

def keys5 : List PatternKey := [⟨4, 31, 1, 2, #[2, 0, 0, 1]⟩]

theorem keysOK5 : keys5.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size4.keys31.contains k) = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK5 k hk))⟩

def keys6 : List PatternKey := [⟨5, 15, 0, 1, #[1, 0, 1, 0, 0]⟩]

theorem keysOK6 : keys6.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys15.contains k) = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys15_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK6 k hk))⟩

def keys7 : List PatternKey := [⟨5, 29, 0, 2, #[1, 0, 0, 1, 0]⟩, ⟨5, 29, 0, 2, #[1, 0, 1, 0, 0]⟩, ⟨5, 29, 0, 2, #[1, 1, 0, 0, 0]⟩, ⟨5, 29, 0, 2, #[2, 0, 0, 0, 0]⟩, ⟨5, 29, 0, 4, #[0, 2, 0, 0, 0]⟩, ⟨5, 29, 2, 3, #[1, 0, 0, 0, 1]⟩]

theorem keysOK7 : keys7.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys29.contains k) = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK7 k hk))⟩

def keys8 : List PatternKey := [⟨5, 31, 0, 2, #[1, 0, 0, 1, 0]⟩, ⟨5, 31, 0, 2, #[1, 1, 0, 0, 0]⟩, ⟨5, 31, 2, 3, #[1, 0, 0, 0, 1]⟩]

theorem keysOK8 : keys8.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys31.contains k) = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK8 k hk))⟩

def keys9 : List PatternKey := [⟨5, 58, 1, 3, #[2, 0, 0, 0, 0]⟩, ⟨5, 58, 1, 4, #[0, 0, 2, 0, 0]⟩]

theorem keysOK9 : keys9.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys58.contains k) = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK9 k hk))⟩

def keys10 : List PatternKey := [⟨5, 59, 0, 3, #[2, 0, 0, 0, 0]⟩]

theorem keysOK10 : keys10.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys59.contains k) = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK10 k hk))⟩

def keys11 : List PatternKey := [⟨5, 62, 1, 2, #[1, 0, 0, 1, 0]⟩, ⟨5, 62, 1, 3, #[1, 0, 0, 0, 1]⟩, ⟨5, 62, 1, 3, #[1, 0, 1, 0, 0]⟩, ⟨5, 62, 1, 3, #[2, 0, 0, 0, 0]⟩, ⟨5, 62, 1, 4, #[0, 0, 2, 0, 0]⟩]

theorem keysOK11 : keys11.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys62.contains k) = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK11 k hk))⟩

def keys12 : List PatternKey := [⟨5, 63, 1, 2, #[1, 0, 0, 1, 0]⟩, ⟨5, 63, 1, 3, #[1, 0, 0, 0, 1]⟩, ⟨5, 63, 1, 3, #[1, 0, 1, 0, 0]⟩]

theorem keysOK12 : keys12.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys63.contains k) = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK12 k hk))⟩

def keys13 : List PatternKey := [⟨5, 126, 1, 2, #[1, 0, 0, 1, 0]⟩]

theorem keysOK13 : keys13.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys126.contains k) = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys126_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK13 k hk))⟩

def keys14 : List PatternKey := [⟨5, 127, 1, 2, #[1, 0, 0, 1, 0]⟩]

theorem keysOK14 : keys14.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys127.contains k) = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys127_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK14 k hk))⟩

def keys15 : List PatternKey := [⟨5, 185, 0, 3, #[2, 0, 0, 0, 0]⟩, ⟨5, 185, 0, 4, #[0, 2, 0, 0, 0]⟩]

theorem keysOK15 : keys15.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys185.contains k) = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK15 k hk))⟩

def keys16 : List PatternKey := [⟨5, 187, 0, 3, #[2, 0, 0, 0, 0]⟩, ⟨5, 187, 0, 5, #[0, 2, 0, 0, 0]⟩]

theorem keysOK16 : keys16.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys187.contains k) = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK16 k hk))⟩

def keys17 : List PatternKey := [⟨5, 220, 2, 3, #[2, 0, 0, 0, 0]⟩]

theorem keysOK17 : keys17.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys220.contains k) = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys220_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK17 k hk))⟩

def keys18 : List PatternKey := [⟨5, 221, 2, 3, #[2, 0, 0, 0, 0]⟩, ⟨5, 221, 2, 7, #[0, 0, 0, 2, 0]⟩]

theorem keysOK18 : keys18.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys221.contains k) = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK18 k hk))⟩

def keys19 : List PatternKey := [⟨5, 223, 4, 6, #[0, 2, 0, 0, 0]⟩]

theorem keysOK19 : keys19.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys223.contains k) = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK19 k hk))⟩

def keys20 : List PatternKey := [⟨6, 61, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 61, 0, 2, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : keys20.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys61.contains k) = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys61_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK20 k hk))⟩

def keys21 : List PatternKey := [⟨6, 121, 0, 3, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : keys21.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys121.contains k) = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys121_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK21 k hk))⟩

def keys22 : List PatternKey := [⟨6, 122, 1, 3, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : keys22.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys122.contains k) = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys122_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK22 k hk))⟩

def keys23 : List PatternKey := [⟨6, 123, 0, 3, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : keys23.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys123.contains k) = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys123_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK23 k hk))⟩

def keys24 : List PatternKey := [⟨6, 126, 1, 3, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK24 : keys24.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys126.contains k) = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys126_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK24 k hk))⟩

def keys25 : List PatternKey := [⟨6, 633, 0, 3, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK25 : keys25.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys633.contains k) = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys633_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK25 k hk))⟩

def keys26 : List PatternKey := [⟨6, 635, 0, 3, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK26 : keys26.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys635.contains k) = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys635_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK26 k hk))⟩

def keys27 : List PatternKey := [⟨6, 659, 0, 1, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK27 : keys27.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys659.contains k) = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys659_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK27 k hk))⟩

def keys28 : List PatternKey := [⟨6, 663, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 663, 0, 4, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK28 : keys28.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys663.contains k) = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys663_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK28 k hk))⟩

def keys29 : List PatternKey := [⟨6, 693, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 693, 0, 4, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK29 : keys29.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys693.contains k) = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys693_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK29 k hk))⟩

def keys30 : List PatternKey := [⟨6, 695, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 695, 0, 4, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK30 : keys30.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys695.contains k) = true := by
  decide +kernel

def targetPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys30, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK30 k hk))⟩

def keys31 : List PatternKey := [⟨6, 700, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 700, 2, 4, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK31 : keys31.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys700.contains k) = true := by
  decide +kernel

def targetPart31 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys31, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys700_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK31 k hk))⟩

def keys32 : List PatternKey := [⟨6, 701, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 701, 2, 4, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK32 : keys32.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys701.contains k) = true := by
  decide +kernel

def targetPart32 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys32, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK32 k hk))⟩

def keys33 : List PatternKey := [⟨6, 762, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 762, 1, 4, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK33 : keys33.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys762.contains k) = true := by
  decide +kernel

def targetPart33 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys33, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK33 k hk))⟩

def keys34 : List PatternKey := [⟨6, 763, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 763, 1, 4, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK34 : keys34.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys763.contains k) = true := by
  decide +kernel

def targetPart34 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys34, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK34 k hk))⟩

def keys35 : List PatternKey := [⟨6, 922, 1, 3, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK35 : keys35.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys922.contains k) = true := by
  decide +kernel

def targetPart35 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys35, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys922_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK35 k hk))⟩

def keys36 : List PatternKey := [⟨6, 923, 1, 3, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK36 : keys36.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys923.contains k) = true := by
  decide +kernel

def targetPart36 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys36, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK36 k hk))⟩

def keys37 : List PatternKey := [⟨6, 954, 1, 3, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK37 : keys37.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys954.contains k) = true := by
  decide +kernel

def targetPart37 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys37, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys954_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK37 k hk))⟩

def keys38 : List PatternKey := [⟨6, 955, 1, 3, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK38 : keys38.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys955.contains k) = true := by
  decide +kernel

def targetPart38 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys38, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK38 k hk))⟩

def keys39 : List PatternKey := [⟨6, 956, 2, 3, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK39 : keys39.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys956.contains k) = true := by
  decide +kernel

def targetPart39 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys39, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys956_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK39 k hk))⟩

def keys40 : List PatternKey := [⟨6, 957, 2, 3, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK40 : keys40.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys957.contains k) = true := by
  decide +kernel

def targetPart40 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys40, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK40 k hk))⟩

def keys41 : List PatternKey := [⟨6, 958, 5, 7, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK41 : keys41.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys958.contains k) = true := by
  decide +kernel

def targetPart41 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys41, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK41 k hk))⟩

def keys42 : List PatternKey := [⟨6, 959, 5, 7, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK42 : keys42.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys959.contains k) = true := by
  decide +kernel

def targetPart42 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys42, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK42 k hk))⟩

def keys43 : List PatternKey := [⟨7, 2355, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK43 : sharedTargetsOK_seven (2355 : ActiveMask 5) keys43 = true := by
  decide +kernel

def targetPart43 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys43, sharedTargetsOK_seven_sound (2355 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK43⟩

def keys44 : List PatternKey := [⟨7, 2359, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK44 : sharedTargetsOK_seven (2359 : ActiveMask 5) keys44 = true := by
  decide +kernel

def targetPart44 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys44, sharedTargetsOK_seven_sound (2359 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK44⟩

def keys45 : List PatternKey := [⟨7, 2421, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK45 : sharedTargetsOK_seven (2421 : ActiveMask 5) keys45 = true := by
  decide +kernel

def targetPart45 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys45, sharedTargetsOK_seven_sound (2421 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK45⟩

def keys46 : List PatternKey := [⟨7, 2423, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK46 : sharedTargetsOK_seven (2423 : ActiveMask 5) keys46 = true := by
  decide +kernel

def targetPart46 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys46, sharedTargetsOK_seven_sound (2423 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK46⟩

def keys47 : List PatternKey := [⟨7, 2428, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK47 : sharedTargetsOK_seven (2428 : ActiveMask 5) keys47 = true := by
  decide +kernel

def targetPart47 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys47, sharedTargetsOK_seven_sound (2428 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK47⟩

def keys48 : List PatternKey := [⟨7, 2429, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK48 : sharedTargetsOK_seven (2429 : ActiveMask 5) keys48 = true := by
  decide +kernel

def targetPart48 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys48, sharedTargetsOK_seven_sound (2429 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK48⟩

def keys49 : List PatternKey := [⟨7, 2554, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK49 : sharedTargetsOK_seven (2554 : ActiveMask 5) keys49 = true := by
  decide +kernel

def targetPart49 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys49, sharedTargetsOK_seven_sound (2554 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK49⟩

def keys50 : List PatternKey := [⟨7, 2555, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK50 : sharedTargetsOK_seven (2555 : ActiveMask 5) keys50 = true := by
  decide +kernel

def targetPart50 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys50, sharedTargetsOK_seven_sound (2555 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK50⟩

def keys51 : List PatternKey := [⟨7, 2874, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK51 : sharedTargetsOK_seven (2874 : ActiveMask 5) keys51 = true := by
  decide +kernel

def targetPart51 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys51, sharedTargetsOK_seven_sound (2874 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK51⟩

def keys52 : List PatternKey := [⟨7, 2875, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK52 : sharedTargetsOK_seven (2875 : ActiveMask 5) keys52 = true := by
  decide +kernel

def targetPart52 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys52, sharedTargetsOK_seven_sound (2875 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK52⟩

def keys53 : List PatternKey := [⟨7, 2938, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK53 : sharedTargetsOK_seven (2938 : ActiveMask 5) keys53 = true := by
  decide +kernel

def targetPart53 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys53, sharedTargetsOK_seven_sound (2938 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK53⟩

def keys54 : List PatternKey := [⟨7, 2939, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK54 : sharedTargetsOK_seven (2939 : ActiveMask 5) keys54 = true := by
  decide +kernel

def targetPart54 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys54, sharedTargetsOK_seven_sound (2939 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK54⟩

def keys55 : List PatternKey := [⟨7, 2940, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK55 : sharedTargetsOK_seven (2940 : ActiveMask 5) keys55 = true := by
  decide +kernel

def targetPart55 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys55, sharedTargetsOK_seven_sound (2940 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK55⟩

def keys56 : List PatternKey := [⟨7, 2941, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK56 : sharedTargetsOK_seven (2941 : ActiveMask 5) keys56 = true := by
  decide +kernel

def targetPart56 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys56, sharedTargetsOK_seven_sound (2941 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK56⟩

def keys57 : List PatternKey := [⟨7, 3066, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK57 : sharedTargetsOK_seven (3066 : ActiveMask 5) keys57 = true := by
  decide +kernel

def targetPart57 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys57, sharedTargetsOK_seven_sound (3066 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK57⟩

def keys58 : List PatternKey := [⟨7, 3067, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK58 : sharedTargetsOK_seven (3067 : ActiveMask 5) keys58 = true := by
  decide +kernel

def targetPart58 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys58, sharedTargetsOK_seven_sound (3067 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK58⟩

def keys59 : List PatternKey := [⟨7, 3898, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK59 : sharedTargetsOK_seven (3898 : ActiveMask 5) keys59 = true := by
  decide +kernel

def targetPart59 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys59, sharedTargetsOK_seven_sound (3898 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK59⟩

def keys60 : List PatternKey := [⟨7, 3899, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK60 : sharedTargetsOK_seven (3899 : ActiveMask 5) keys60 = true := by
  decide +kernel

def targetPart60 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys60, sharedTargetsOK_seven_sound (3899 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK60⟩

def keys61 : List PatternKey := [⟨7, 3962, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK61 : sharedTargetsOK_seven (3962 : ActiveMask 5) keys61 = true := by
  decide +kernel

def targetPart61 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys61, sharedTargetsOK_seven_sound (3962 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK61⟩

def keys62 : List PatternKey := [⟨7, 3963, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK62 : sharedTargetsOK_seven (3963 : ActiveMask 5) keys62 = true := by
  decide +kernel

def targetPart62 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys62, sharedTargetsOK_seven_sound (3963 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK62⟩

def keys63 : List PatternKey := [⟨7, 3964, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK63 : sharedTargetsOK_seven (3964 : ActiveMask 5) keys63 = true := by
  decide +kernel

def targetPart63 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys63, sharedTargetsOK_seven_sound (3964 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK63⟩

def keys64 : List PatternKey := [⟨7, 3965, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK64 : sharedTargetsOK_seven (3965 : ActiveMask 5) keys64 = true := by
  decide +kernel

def targetPart64 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys64, sharedTargetsOK_seven_sound (3965 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK64⟩

def keys65 : List PatternKey := [⟨7, 3966, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK65 : sharedTargetsOK_seven (3966 : ActiveMask 5) keys65 = true := by
  decide +kernel

def targetPart65 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys65, sharedTargetsOK_seven_sound (3966 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK65⟩

def keys66 : List PatternKey := [⟨7, 3967, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK66 : sharedTargetsOK_seven (3967 : ActiveMask 5) keys66 = true := by
  decide +kernel

def targetPart66 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys66, sharedTargetsOK_seven_sound (3967 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK66⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨3, 3, 0, 1, #[2, 0, 2]⟩, targetPart0.property _ (by decide +kernel)⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨3, 3, 0, 1, #[2, 1, 1]⟩, targetPart0.property _ (by decide +kernel)⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨3, 3, 0, 1, #[3, 0, 1]⟩, targetPart0.property _ (by decide +kernel)⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨4, 7, 0, 1, #[1, 0, 1, 1]⟩, targetPart1.property _ (by decide +kernel)⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨4, 7, 0, 1, #[1, 0, 2, 0]⟩, targetPart1.property _ (by decide +kernel)⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨4, 7, 0, 1, #[1, 1, 1, 0]⟩, targetPart1.property _ (by decide +kernel)⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨4, 7, 0, 1, #[2, 0, 1, 0]⟩, targetPart1.property _ (by decide +kernel)⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨4, 13, 0, 2, #[2, 0, 0, 1]⟩, targetPart2.property _ (by decide +kernel)⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨4, 13, 0, 2, #[2, 0, 1, 0]⟩, targetPart2.property _ (by decide +kernel)⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨4, 13, 0, 2, #[2, 1, 0, 0]⟩, targetPart2.property _ (by decide +kernel)⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨4, 13, 0, 2, #[3, 0, 0, 0]⟩, targetPart2.property _ (by decide +kernel)⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨4, 15, 0, 2, #[2, 0, 0, 1]⟩, targetPart3.property _ (by decide +kernel)⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨4, 15, 0, 2, #[2, 1, 0, 0]⟩, targetPart3.property _ (by decide +kernel)⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨4, 30, 1, 2, #[2, 0, 0, 1]⟩, targetPart4.property _ (by decide +kernel)⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨4, 31, 1, 2, #[2, 0, 0, 1]⟩, targetPart5.property _ (by decide +kernel)⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨5, 15, 0, 1, #[1, 0, 1, 0, 0]⟩, targetPart6.property _ (by decide +kernel)⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨5, 29, 0, 2, #[1, 0, 0, 1, 0]⟩, targetPart7.property _ (by decide +kernel)⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨5, 29, 0, 2, #[1, 0, 1, 0, 0]⟩, targetPart7.property _ (by decide +kernel)⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨5, 29, 0, 2, #[1, 1, 0, 0, 0]⟩, targetPart7.property _ (by decide +kernel)⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨5, 29, 0, 2, #[2, 0, 0, 0, 0]⟩, targetPart7.property _ (by decide +kernel)⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨5, 29, 0, 4, #[0, 2, 0, 0, 0]⟩, targetPart7.property _ (by decide +kernel)⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨5, 29, 2, 3, #[1, 0, 0, 0, 1]⟩, targetPart7.property _ (by decide +kernel)⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨5, 31, 0, 2, #[1, 0, 0, 1, 0]⟩, targetPart8.property _ (by decide +kernel)⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨5, 31, 0, 2, #[1, 1, 0, 0, 0]⟩, targetPart8.property _ (by decide +kernel)⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨5, 31, 2, 3, #[1, 0, 0, 0, 1]⟩, targetPart8.property _ (by decide +kernel)⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨5, 58, 1, 3, #[2, 0, 0, 0, 0]⟩, targetPart9.property _ (by decide +kernel)⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨5, 58, 1, 4, #[0, 0, 2, 0, 0]⟩, targetPart9.property _ (by decide +kernel)⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨5, 59, 0, 3, #[2, 0, 0, 0, 0]⟩, targetPart10.property _ (by decide +kernel)⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨5, 62, 1, 2, #[1, 0, 0, 1, 0]⟩, targetPart11.property _ (by decide +kernel)⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨5, 62, 1, 3, #[1, 0, 0, 0, 1]⟩, targetPart11.property _ (by decide +kernel)⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨5, 62, 1, 3, #[1, 0, 1, 0, 0]⟩, targetPart11.property _ (by decide +kernel)⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨5, 62, 1, 3, #[2, 0, 0, 0, 0]⟩, targetPart11.property _ (by decide +kernel)⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨5, 62, 1, 4, #[0, 0, 2, 0, 0]⟩, targetPart11.property _ (by decide +kernel)⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨5, 63, 1, 2, #[1, 0, 0, 1, 0]⟩, targetPart12.property _ (by decide +kernel)⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨5, 63, 1, 3, #[1, 0, 0, 0, 1]⟩, targetPart12.property _ (by decide +kernel)⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨5, 63, 1, 3, #[1, 0, 1, 0, 0]⟩, targetPart12.property _ (by decide +kernel)⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨5, 126, 1, 2, #[1, 0, 0, 1, 0]⟩, targetPart13.property _ (by decide +kernel)⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨5, 127, 1, 2, #[1, 0, 0, 1, 0]⟩, targetPart14.property _ (by decide +kernel)⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨5, 185, 0, 3, #[2, 0, 0, 0, 0]⟩, targetPart15.property _ (by decide +kernel)⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨5, 185, 0, 4, #[0, 2, 0, 0, 0]⟩, targetPart15.property _ (by decide +kernel)⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨5, 187, 0, 3, #[2, 0, 0, 0, 0]⟩, targetPart16.property _ (by decide +kernel)⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨5, 187, 0, 5, #[0, 2, 0, 0, 0]⟩, targetPart16.property _ (by decide +kernel)⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨5, 220, 2, 3, #[2, 0, 0, 0, 0]⟩, targetPart17.property _ (by decide +kernel)⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨5, 221, 2, 3, #[2, 0, 0, 0, 0]⟩, targetPart18.property _ (by decide +kernel)⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨5, 221, 2, 7, #[0, 0, 0, 2, 0]⟩, targetPart18.property _ (by decide +kernel)⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨5, 223, 4, 6, #[0, 2, 0, 0, 0]⟩, targetPart19.property _ (by decide +kernel)⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨6, 61, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, targetPart20.property _ (by decide +kernel)⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨6, 61, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, targetPart20.property _ (by decide +kernel)⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨6, 121, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, targetPart21.property _ (by decide +kernel)⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨6, 122, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, targetPart22.property _ (by decide +kernel)⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨6, 123, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, targetPart23.property _ (by decide +kernel)⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨6, 126, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, targetPart24.property _ (by decide +kernel)⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨6, 633, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, targetPart25.property _ (by decide +kernel)⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨6, 635, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, targetPart26.property _ (by decide +kernel)⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨6, 659, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, targetPart27.property _ (by decide +kernel)⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨6, 663, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, targetPart28.property _ (by decide +kernel)⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨6, 663, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, targetPart28.property _ (by decide +kernel)⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨6, 693, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, targetPart29.property _ (by decide +kernel)⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨6, 693, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, targetPart29.property _ (by decide +kernel)⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨6, 695, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, targetPart30.property _ (by decide +kernel)⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨6, 695, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, targetPart30.property _ (by decide +kernel)⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨6, 700, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, targetPart31.property _ (by decide +kernel)⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨6, 700, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, targetPart31.property _ (by decide +kernel)⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨6, 701, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, targetPart32.property _ (by decide +kernel)⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨6, 701, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, targetPart32.property _ (by decide +kernel)⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨6, 762, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, targetPart33.property _ (by decide +kernel)⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨6, 762, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, targetPart33.property _ (by decide +kernel)⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨6, 763, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, targetPart34.property _ (by decide +kernel)⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨6, 763, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, targetPart34.property _ (by decide +kernel)⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨6, 922, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, targetPart35.property _ (by decide +kernel)⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨6, 923, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, targetPart36.property _ (by decide +kernel)⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨6, 954, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, targetPart37.property _ (by decide +kernel)⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨6, 955, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, targetPart38.property _ (by decide +kernel)⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨6, 956, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, targetPart39.property _ (by decide +kernel)⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨6, 957, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, targetPart40.property _ (by decide +kernel)⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨6, 958, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, targetPart41.property _ (by decide +kernel)⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨6, 959, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, targetPart42.property _ (by decide +kernel)⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 2355, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _ (by decide +kernel)⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 2359, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _ (by decide +kernel)⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 2421, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _ (by decide +kernel)⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 2423, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _ (by decide +kernel)⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 2428, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _ (by decide +kernel)⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 2429, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _ (by decide +kernel)⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 2554, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _ (by decide +kernel)⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 2555, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _ (by decide +kernel)⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 2874, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _ (by decide +kernel)⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 2875, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart52.property _ (by decide +kernel)⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 2938, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart53.property _ (by decide +kernel)⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 2939, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart54.property _ (by decide +kernel)⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 2940, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart55.property _ (by decide +kernel)⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 2941, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart56.property _ (by decide +kernel)⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 3066, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart57.property _ (by decide +kernel)⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 3067, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart58.property _ (by decide +kernel)⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 3898, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart59.property _ (by decide +kernel)⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 3899, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart60.property _ (by decide +kernel)⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 3962, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart61.property _ (by decide +kernel)⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 3963, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart62.property _ (by decide +kernel)⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 3964, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart63.property _ (by decide +kernel)⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 3965, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart64.property _ (by decide +kernel)⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 3966, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart65.property _ (by decide +kernel)⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 3967, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart66.property _ (by decide +kernel)⟩

def pattern0 : Pattern :=
  replayPatternAt 4 ⟨61, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-136483) 67108864, #[(⟨6, 61, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 61, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2355, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2359, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2428, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2874, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2875, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2938, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2939, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2940, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2941, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3066, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3067, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3898, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3899, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3962, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3963, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3964, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3965, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × ReplayPermutation) := [(target46, ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩), (target77, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (target78, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (target79, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (target80, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (target81, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (target82, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (target83, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (target84, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (target85, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (target86, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (target87, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (target88, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (target89, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (target90, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (target91, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (target92, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (target85, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (target86, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (target87, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (target88, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (target89, ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩), (target90, ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩), (target91, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (target92, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (target93, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (target94, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (target95, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (target96, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (target97, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (target98, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (target99, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (target100, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowDirectOK pattern0 sizeOK0 3 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 1 ⟨3, (0, 1), (0, 2), #[2, 0, 1]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (4893707) 67108864, #[(⟨3, 3, 0, 1, #[2, 0, 1]⟩, 1), (⟨3, 3, 0, 1, #[3, 0, 1]⟩, -1), (⟨4, 7, 0, 1, #[2, 0, 1, 0]⟩, -1), (⟨4, 15, 0, 2, #[2, 1, 0, 0]⟩, -1), (⟨4, 15, 0, 2, #[2, 0, 0, 1]⟩, -1), (⟨4, 31, 1, 2, #[2, 0, 0, 1]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × ReplayPermutation) := [(target2, ⟨#[0, 1, 2], #[0, 1, 2]⟩), (target6, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (target11, ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩), (target12, ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩), (target14, ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowDirectOK pattern1 sizeOK1 0 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 1 ⟨3, (0, 1), (0, 2), #[2, 0, 1]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (1966439) 33554432, #[(⟨3, 3, 0, 1, #[2, 0, 1]⟩, 1), (⟨3, 3, 0, 1, #[2, 0, 2]⟩, -1), (⟨4, 13, 0, 2, #[2, 1, 0, 0]⟩, -1), (⟨4, 15, 0, 2, #[2, 1, 0, 0]⟩, -1), (⟨4, 30, 1, 2, #[2, 0, 0, 1]⟩, -1), (⟨4, 31, 1, 2, #[2, 0, 0, 1]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × ReplayPermutation) := [(target0, ⟨#[0, 1, 2], #[0, 1, 2]⟩), (target9, ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩), (target12, ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩), (target13, ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩), (target14, ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowDirectOK pattern2 sizeOK2 2 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 1 ⟨3, (0, 1), (0, 2), #[2, 0, 1]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-9843095) 67108864, #[(⟨3, 3, 0, 1, #[2, 0, 1]⟩, 1), (⟨3, 3, 0, 1, #[2, 1, 1]⟩, -1), (⟨4, 13, 0, 2, #[2, 0, 0, 1]⟩, -1), (⟨4, 15, 0, 2, #[2, 0, 0, 1]⟩, -1), (⟨4, 30, 1, 2, #[2, 0, 0, 1]⟩, -1), (⟨4, 31, 1, 2, #[2, 0, 0, 1]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × ReplayPermutation) := [(target1, ⟨#[0, 1, 2], #[0, 1, 2]⟩), (target7, ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩), (target11, ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩), (target13, ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩), (target14, ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowDirectOK pattern3 sizeOK3 1 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 1), (0, 3), #[2, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-1673641) 33554432, #[(⟨4, 13, 0, 2, #[2, 0, 0, 0]⟩, 1), (⟨4, 13, 0, 2, #[3, 0, 0, 0]⟩, -1), (⟨5, 29, 0, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 59, 0, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 185, 0, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 5, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 4, 6, #[0, 2, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × ReplayPermutation) := [(target10, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (target19, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (target27, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (target31, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (target40, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (target39, ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩), (target41, ⟨#[1, 0, 4, 3, 2], #[1, 0, 4, 3, 2]⟩), (target43, ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩), (target45, ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowDirectOK pattern4 sizeOK4 0 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 1), (0, 3), #[2, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-1765101) 67108864, #[(⟨4, 13, 0, 2, #[2, 0, 0, 0]⟩, 1), (⟨4, 13, 0, 2, #[2, 1, 0, 0]⟩, -1), (⟨5, 29, 0, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 59, 0, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 185, 0, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 187, 0, 5, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 223, 4, 6, #[0, 2, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × ReplayPermutation) := [(target9, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (target20, ⟨#[1, 0, 3, 2, 4], #[1, 0, 3, 2, 4]⟩), (target27, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (target38, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (target40, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (target32, ⟨#[2, 0, 4, 1, 3], #[1, 3, 0, 4, 2]⟩), (target41, ⟨#[1, 0, 4, 3, 2], #[1, 0, 4, 3, 2]⟩), (target44, ⟨#[3, 0, 4, 2, 1], #[1, 4, 3, 0, 2]⟩), (target45, ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowDirectOK pattern5 sizeOK5 1 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 1), (0, 3), #[2, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (1177481) 16777216, #[(⟨4, 13, 0, 2, #[2, 0, 0, 0]⟩, 1), (⟨4, 13, 0, 2, #[2, 0, 1, 0]⟩, -1), (⟨5, 58, 1, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 185, 0, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 220, 2, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 223, 4, 6, #[0, 2, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × ReplayPermutation) := [(target8, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (target25, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (target31, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (target38, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (target40, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (target42, ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩), (target43, ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩), (target44, ⟨#[3, 0, 4, 2, 1], #[1, 4, 3, 0, 2]⟩), (target45, ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowDirectOK pattern6 sizeOK6 2 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 1), (0, 3), #[2, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (1708931) 67108864, #[(⟨4, 13, 0, 2, #[2, 0, 0, 0]⟩, 1), (⟨4, 13, 0, 2, #[2, 0, 0, 1]⟩, -1), (⟨5, 58, 1, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 185, 0, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 187, 0, 5, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 220, 2, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 223, 4, 6, #[0, 2, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × ReplayPermutation) := [(target7, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (target26, ⟨#[2, 0, 4, 1, 3], #[1, 3, 0, 4, 2]⟩), (target39, ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩), (target32, ⟨#[2, 0, 4, 1, 3], #[1, 3, 0, 4, 2]⟩), (target41, ⟨#[1, 0, 4, 3, 2], #[1, 0, 4, 3, 2]⟩), (target42, ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩), (target43, ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩), (target44, ⟨#[3, 0, 4, 2, 1], #[1, 4, 3, 0, 2]⟩), (target45, ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowDirectOK pattern7 sizeOK7 3 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 2 ⟨7, (0, 1), (0, 2), #[1, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (-164471) 67108864, #[(⟨4, 7, 0, 1, #[1, 0, 1, 0]⟩, 1), (⟨4, 7, 0, 1, #[2, 0, 1, 0]⟩, -1), (⟨5, 15, 0, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 31, 0, 2, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 31, 0, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 63, 1, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 31, 2, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 63, 1, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 63, 1, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 127, 1, 2, #[1, 0, 0, 1, 0]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × ReplayPermutation) := [(target6, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (target15, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (target22, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (target23, ⟨#[0, 3, 1, 4, 2], #[0, 2, 4, 1, 3]⟩), (target33, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (target24, ⟨#[0, 3, 4, 1, 2], #[0, 3, 4, 1, 2]⟩), (target34, ⟨#[0, 2, 4, 3, 1], #[0, 4, 1, 3, 2]⟩), (target35, ⟨#[0, 4, 2, 3, 1], #[0, 4, 2, 3, 1]⟩), (target37, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowDirectOK pattern8 sizeOK8 0 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  replayPatternAt 2 ⟨7, (0, 1), (0, 2), #[1, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (-3972543) 67108864, #[(⟨4, 7, 0, 1, #[1, 0, 1, 0]⟩, 1), (⟨4, 7, 0, 1, #[1, 0, 2, 0]⟩, -1), (⟨5, 29, 0, 2, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 31, 0, 2, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 63, 1, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 62, 1, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 63, 1, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 126, 1, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 127, 1, 2, #[1, 0, 0, 1, 0]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × ReplayPermutation) := [(target4, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (target18, ⟨#[0, 3, 1, 4, 2], #[0, 2, 4, 1, 3]⟩), (target23, ⟨#[0, 3, 1, 4, 2], #[0, 2, 4, 1, 3]⟩), (target28, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (target33, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (target30, ⟨#[0, 4, 2, 3, 1], #[0, 4, 2, 3, 1]⟩), (target35, ⟨#[0, 4, 2, 3, 1], #[0, 4, 2, 3, 1]⟩), (target36, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (target37, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowDirectOK pattern9 sizeOK9 2 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 2 ⟨7, (0, 1), (0, 2), #[1, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (725991) 67108864, #[(⟨4, 7, 0, 1, #[1, 0, 1, 0]⟩, 1), (⟨4, 7, 0, 1, #[1, 1, 1, 0]⟩, -1), (⟨5, 29, 0, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 31, 0, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 62, 1, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 63, 1, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 62, 1, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 63, 1, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 126, 1, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 127, 1, 2, #[1, 0, 0, 1, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × ReplayPermutation) := [(target5, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (target16, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (target22, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (target28, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (target33, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (target29, ⟨#[0, 2, 4, 3, 1], #[0, 4, 1, 3, 2]⟩), (target34, ⟨#[0, 2, 4, 3, 1], #[0, 4, 1, 3, 2]⟩), (target36, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (target37, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowDirectOK pattern10 sizeOK10 1 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 2 ⟨7, (0, 1), (0, 2), #[1, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (2427279) 67108864, #[(⟨4, 7, 0, 1, #[1, 0, 1, 0]⟩, 1), (⟨4, 7, 0, 1, #[1, 0, 1, 1]⟩, -1), (⟨5, 29, 2, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 31, 2, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 62, 1, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 63, 1, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 62, 1, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 63, 1, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 126, 1, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 127, 1, 2, #[1, 0, 0, 1, 0]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × ReplayPermutation) := [(target3, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (target21, ⟨#[0, 3, 4, 1, 2], #[0, 3, 4, 1, 2]⟩), (target24, ⟨#[0, 3, 4, 1, 2], #[0, 3, 4, 1, 2]⟩), (target29, ⟨#[0, 2, 4, 3, 1], #[0, 4, 1, 3, 2]⟩), (target34, ⟨#[0, 2, 4, 3, 1], #[0, 4, 1, 3, 2]⟩), (target30, ⟨#[0, 4, 2, 3, 1], #[0, 4, 2, 3, 1]⟩), (target35, ⟨#[0, 4, 2, 3, 1], #[0, 4, 2, 3, 1]⟩), (target36, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (target37, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowDirectOK pattern11 sizeOK11 3 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 3 ⟨29, (0, 1), (0, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (872203) 33554432, #[(⟨5, 29, 0, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 29, 0, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 61, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 123, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 663, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 663, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × ReplayPermutation) := [(target19, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (target47, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (target50, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (target51, ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩), (target53, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (target55, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (target59, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (target63, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (target67, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (target56, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (target60, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (target64, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (target68, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (target70, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (target72, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (target74, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (target76, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨29, (0, 1), (0, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-3137011) 33554432, #[(⟨5, 29, 0, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 29, 0, 2, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 121, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 123, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 633, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 693, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 693, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × ReplayPermutation) := [(target18, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (target48, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (target50, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (target52, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (target53, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (target57, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (target59, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (target65, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (target67, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (target58, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (target60, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (target66, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (target68, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (target71, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (target72, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (target75, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (target76, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨29, (0, 1), (0, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (-88025) 33554432, #[(⟨5, 29, 0, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 29, 0, 2, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 122, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 633, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × ReplayPermutation) := [(target17, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (target49, ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩), (target51, ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩), (target52, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (target53, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (target61, ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩), (target63, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (target65, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (target67, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (target62, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (target64, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (target66, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (target68, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (target73, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (target74, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (target75, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (target76, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨29, (0, 1), (0, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (228873) 16777216, #[(⟨5, 29, 0, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 29, 0, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 659, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 663, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 693, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × ReplayPermutation) := [(target16, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (target54, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (target55, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (target57, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (target59, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (target61, ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩), (target63, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (target65, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (target67, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (target69, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (target70, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (target71, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (target72, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (target73, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (target74, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (target75, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (target76, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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

end EN.Certificate.ReplayDegreeRows.Rows01504
