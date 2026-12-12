module

public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeDirect
public import EN.Certificate.ReplayMin.Minimum3
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayCatalogueKeys.Size4Part000
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows02080

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys0 : List PatternKey := [⟨3, 3, 0, 0, #[0, 1, 1]⟩, ⟨3, 3, 0, 0, #[0, 1, 3]⟩, ⟨3, 3, 0, 0, #[0, 2, 0]⟩, ⟨3, 3, 0, 0, #[0, 2, 2]⟩, ⟨3, 3, 0, 0, #[1, 1, 0]⟩, ⟨3, 3, 0, 0, #[1, 1, 2]⟩]

theorem keysOK0 : sharedTargetsOK (3 : ActiveMask 1) keys0 = true := by
  decide +kernel

def targetPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys0, sharedTargetsOK_sound (3 : ActiveMask 1)
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) _ keysOK0⟩

def keys1 : List PatternKey := [⟨4, 7, 0, 0, #[0, 1, 0, 0]⟩, ⟨4, 7, 0, 0, #[0, 1, 0, 2]⟩]

theorem keysOK1 : keys1.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size4.keys7.contains k) = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size4.keys7_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK1 k hk))⟩

def keys2 : List PatternKey := [⟨4, 13, 0, 0, #[0, 0, 0, 3]⟩, ⟨4, 13, 0, 0, #[0, 0, 1, 2]⟩, ⟨4, 13, 0, 0, #[0, 1, 0, 0]⟩, ⟨4, 13, 0, 0, #[0, 1, 0, 2]⟩, ⟨4, 13, 0, 0, #[0, 1, 2, 0]⟩, ⟨4, 13, 2, 2, #[0, 0, 0, 1]⟩, ⟨4, 13, 2, 2, #[0, 1, 0, 2]⟩, ⟨4, 13, 2, 2, #[0, 1, 1, 1]⟩, ⟨4, 13, 2, 2, #[0, 2, 0, 1]⟩, ⟨4, 13, 2, 2, #[1, 1, 0, 1]⟩]

theorem keysOK2 : keys2.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size4.keys13.contains k) = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK2 k hk))⟩

def keys3 : List PatternKey := [⟨4, 15, 0, 0, #[0, 1, 0, 0]⟩, ⟨4, 15, 0, 0, #[0, 1, 0, 2]⟩, ⟨4, 15, 2, 2, #[0, 0, 0, 1]⟩, ⟨4, 15, 2, 2, #[0, 0, 2, 1]⟩]

theorem keysOK3 : keys3.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size4.keys15.contains k) = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK3 k hk))⟩

def keys4 : List PatternKey := [⟨4, 30, 1, 1, #[0, 0, 1, 0]⟩, ⟨4, 30, 1, 1, #[0, 0, 1, 2]⟩]

theorem keysOK4 : keys4.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size4.keys30.contains k) = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size4.keys30_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK4 k hk))⟩

def keys5 : List PatternKey := [⟨4, 31, 1, 1, #[0, 0, 1, 0]⟩, ⟨4, 31, 1, 1, #[0, 0, 1, 2]⟩]

theorem keysOK5 : keys5.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size4.keys31.contains k) = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK5 k hk))⟩

def keys6 : List PatternKey := [⟨5, 29, 0, 0, #[0, 0, 0, 0, 2]⟩, ⟨5, 29, 0, 0, #[0, 0, 2, 0, 0]⟩, ⟨5, 29, 2, 2, #[0, 1, 0, 1, 0]⟩, ⟨5, 29, 4, 4, #[1, 0, 1, 0, 0]⟩]

theorem keysOK6 : keys6.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys29.contains k) = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK6 k hk))⟩

def keys7 : List PatternKey := [⟨5, 58, 1, 1, #[0, 0, 0, 0, 2]⟩, ⟨5, 58, 1, 1, #[0, 2, 0, 0, 0]⟩, ⟨5, 58, 1, 1, #[1, 1, 0, 0, 0]⟩, ⟨5, 58, 3, 3, #[0, 0, 1, 0, 1]⟩]

theorem keysOK7 : keys7.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys58.contains k) = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK7 k hk))⟩

def keys8 : List PatternKey := [⟨5, 59, 0, 0, #[0, 0, 0, 0, 2]⟩, ⟨5, 59, 3, 3, #[0, 1, 0, 0, 1]⟩]

theorem keysOK8 : keys8.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys59.contains k) = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK8 k hk))⟩

def keys9 : List PatternKey := [⟨5, 62, 1, 1, #[0, 0, 0, 0, 2]⟩, ⟨5, 62, 1, 1, #[0, 2, 0, 0, 0]⟩, ⟨5, 62, 3, 3, #[0, 0, 0, 1, 1]⟩, ⟨5, 62, 4, 4, #[1, 1, 0, 0, 0]⟩]

theorem keysOK9 : keys9.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys62.contains k) = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK9 k hk))⟩

def keys10 : List PatternKey := [⟨5, 185, 0, 0, #[0, 0, 0, 0, 2]⟩, ⟨5, 185, 0, 0, #[0, 0, 0, 2, 0]⟩, ⟨5, 185, 3, 3, #[0, 1, 0, 0, 1]⟩, ⟨5, 185, 4, 4, #[1, 0, 1, 0, 0]⟩]

theorem keysOK10 : keys10.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys185.contains k) = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK10 k hk))⟩

def keys11 : List PatternKey := [⟨5, 187, 0, 0, #[0, 0, 0, 0, 2]⟩, ⟨5, 187, 0, 0, #[0, 0, 0, 2, 0]⟩, ⟨5, 187, 3, 3, #[0, 0, 1, 0, 1]⟩, ⟨5, 187, 5, 5, #[1, 0, 0, 1, 0]⟩]

theorem keysOK11 : keys11.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys187.contains k) = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK11 k hk))⟩

def keys12 : List PatternKey := [⟨5, 220, 2, 2, #[0, 0, 0, 0, 2]⟩, ⟨5, 220, 2, 2, #[0, 0, 0, 1, 1]⟩]

theorem keysOK12 : keys12.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys220.contains k) = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys220_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK12 k hk))⟩

def keys13 : List PatternKey := [⟨5, 221, 2, 2, #[0, 0, 0, 0, 2]⟩, ⟨5, 221, 2, 2, #[0, 0, 2, 0, 0]⟩, ⟨5, 221, 3, 3, #[0, 0, 0, 1, 1]⟩, ⟨5, 221, 7, 7, #[0, 1, 0, 1, 0]⟩]

theorem keysOK13 : keys13.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys221.contains k) = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK13 k hk))⟩

def keys14 : List PatternKey := [⟨5, 223, 4, 4, #[0, 0, 0, 0, 2]⟩, ⟨5, 223, 6, 6, #[0, 0, 1, 0, 1]⟩]

theorem keysOK14 : keys14.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys223.contains k) = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK14 k hk))⟩

def keys15 : List PatternKey := [⟨6, 122, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 122, 5, 5, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK15 : keys15.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys122.contains k) = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys122_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK15 k hk))⟩

def keys16 : List PatternKey := [⟨6, 246, 1, 1, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK16 : keys16.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys246.contains k) = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys246_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK16 k hk))⟩

def keys17 : List PatternKey := [⟨6, 694, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 694, 5, 5, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK17 : keys17.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys694.contains k) = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK17 k hk))⟩

def keys18 : List PatternKey := [⟨6, 700, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 700, 7, 7, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK18 : keys18.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys700.contains k) = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys700_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK18 k hk))⟩

def keys19 : List PatternKey := [⟨6, 758, 1, 1, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK19 : keys19.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys758.contains k) = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys758_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK19 k hk))⟩

def keys20 : List PatternKey := [⟨6, 760, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 760, 7, 7, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : keys20.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys760.contains k) = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK20 k hk))⟩

def keys21 : List PatternKey := [⟨6, 762, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 762, 7, 7, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : keys21.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys762.contains k) = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK21 k hk))⟩

def keys22 : List PatternKey := [⟨6, 1749, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 1749, 7, 7, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : keys22.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys1749.contains k) = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK22 k hk))⟩

def keys23 : List PatternKey := [⟨6, 1780, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 1780, 6, 6, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : keys23.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys1780.contains k) = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK23 k hk))⟩

def keys24 : List PatternKey := [⟨6, 1781, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 1781, 9, 9, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK24 : keys24.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys1781.contains k) = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK24 k hk))⟩

def keys25 : List PatternKey := [⟨6, 1881, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 1881, 9, 9, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK25 : keys25.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys1881.contains k) = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK25 k hk))⟩

def keys26 : List PatternKey := [⟨6, 1883, 6, 6, #[0, 0, 1, 0, 0, 0]⟩]

theorem keysOK26 : keys26.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys1883.contains k) = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK26 k hk))⟩

def keys27 : List PatternKey := [⟨6, 1885, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 1885, 9, 9, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK27 : keys27.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys1885.contains k) = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK27 k hk))⟩

def keys28 : List PatternKey := [⟨6, 1887, 6, 6, #[0, 0, 1, 0, 0, 0]⟩]

theorem keysOK28 : keys28.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys1887.contains k) = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK28 k hk))⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨3, 3, 0, 0, #[0, 1, 1]⟩, targetPart0.property _ (by decide +kernel)⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨3, 3, 0, 0, #[0, 1, 3]⟩, targetPart0.property _ (by decide +kernel)⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨3, 3, 0, 0, #[0, 2, 0]⟩, targetPart0.property _ (by decide +kernel)⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨3, 3, 0, 0, #[0, 2, 2]⟩, targetPart0.property _ (by decide +kernel)⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨3, 3, 0, 0, #[1, 1, 0]⟩, targetPart0.property _ (by decide +kernel)⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨3, 3, 0, 0, #[1, 1, 2]⟩, targetPart0.property _ (by decide +kernel)⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨4, 7, 0, 0, #[0, 1, 0, 0]⟩, targetPart1.property _ (by decide +kernel)⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨4, 7, 0, 0, #[0, 1, 0, 2]⟩, targetPart1.property _ (by decide +kernel)⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨4, 13, 0, 0, #[0, 0, 0, 3]⟩, targetPart2.property _ (by decide +kernel)⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨4, 13, 0, 0, #[0, 0, 1, 2]⟩, targetPart2.property _ (by decide +kernel)⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨4, 13, 0, 0, #[0, 1, 0, 0]⟩, targetPart2.property _ (by decide +kernel)⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨4, 13, 0, 0, #[0, 1, 0, 2]⟩, targetPart2.property _ (by decide +kernel)⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨4, 13, 0, 0, #[0, 1, 2, 0]⟩, targetPart2.property _ (by decide +kernel)⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨4, 13, 2, 2, #[0, 0, 0, 1]⟩, targetPart2.property _ (by decide +kernel)⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨4, 13, 2, 2, #[0, 1, 0, 2]⟩, targetPart2.property _ (by decide +kernel)⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨4, 13, 2, 2, #[0, 1, 1, 1]⟩, targetPart2.property _ (by decide +kernel)⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨4, 13, 2, 2, #[0, 2, 0, 1]⟩, targetPart2.property _ (by decide +kernel)⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨4, 13, 2, 2, #[1, 1, 0, 1]⟩, targetPart2.property _ (by decide +kernel)⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨4, 15, 0, 0, #[0, 1, 0, 0]⟩, targetPart3.property _ (by decide +kernel)⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨4, 15, 0, 0, #[0, 1, 0, 2]⟩, targetPart3.property _ (by decide +kernel)⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨4, 15, 2, 2, #[0, 0, 0, 1]⟩, targetPart3.property _ (by decide +kernel)⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨4, 15, 2, 2, #[0, 0, 2, 1]⟩, targetPart3.property _ (by decide +kernel)⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨4, 30, 1, 1, #[0, 0, 1, 0]⟩, targetPart4.property _ (by decide +kernel)⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨4, 30, 1, 1, #[0, 0, 1, 2]⟩, targetPart4.property _ (by decide +kernel)⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨4, 31, 1, 1, #[0, 0, 1, 0]⟩, targetPart5.property _ (by decide +kernel)⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨4, 31, 1, 1, #[0, 0, 1, 2]⟩, targetPart5.property _ (by decide +kernel)⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨5, 29, 0, 0, #[0, 0, 0, 0, 2]⟩, targetPart6.property _ (by decide +kernel)⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨5, 29, 0, 0, #[0, 0, 2, 0, 0]⟩, targetPart6.property _ (by decide +kernel)⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨5, 29, 2, 2, #[0, 1, 0, 1, 0]⟩, targetPart6.property _ (by decide +kernel)⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨5, 29, 4, 4, #[1, 0, 1, 0, 0]⟩, targetPart6.property _ (by decide +kernel)⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨5, 58, 1, 1, #[0, 0, 0, 0, 2]⟩, targetPart7.property _ (by decide +kernel)⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨5, 58, 1, 1, #[0, 2, 0, 0, 0]⟩, targetPart7.property _ (by decide +kernel)⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨5, 58, 1, 1, #[1, 1, 0, 0, 0]⟩, targetPart7.property _ (by decide +kernel)⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨5, 58, 3, 3, #[0, 0, 1, 0, 1]⟩, targetPart7.property _ (by decide +kernel)⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨5, 59, 0, 0, #[0, 0, 0, 0, 2]⟩, targetPart8.property _ (by decide +kernel)⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨5, 59, 3, 3, #[0, 1, 0, 0, 1]⟩, targetPart8.property _ (by decide +kernel)⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨5, 62, 1, 1, #[0, 0, 0, 0, 2]⟩, targetPart9.property _ (by decide +kernel)⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨5, 62, 1, 1, #[0, 2, 0, 0, 0]⟩, targetPart9.property _ (by decide +kernel)⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨5, 62, 3, 3, #[0, 0, 0, 1, 1]⟩, targetPart9.property _ (by decide +kernel)⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨5, 62, 4, 4, #[1, 1, 0, 0, 0]⟩, targetPart9.property _ (by decide +kernel)⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨5, 185, 0, 0, #[0, 0, 0, 0, 2]⟩, targetPart10.property _ (by decide +kernel)⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨5, 185, 0, 0, #[0, 0, 0, 2, 0]⟩, targetPart10.property _ (by decide +kernel)⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨5, 185, 3, 3, #[0, 1, 0, 0, 1]⟩, targetPart10.property _ (by decide +kernel)⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨5, 185, 4, 4, #[1, 0, 1, 0, 0]⟩, targetPart10.property _ (by decide +kernel)⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨5, 187, 0, 0, #[0, 0, 0, 0, 2]⟩, targetPart11.property _ (by decide +kernel)⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨5, 187, 0, 0, #[0, 0, 0, 2, 0]⟩, targetPart11.property _ (by decide +kernel)⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨5, 187, 3, 3, #[0, 0, 1, 0, 1]⟩, targetPart11.property _ (by decide +kernel)⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨5, 187, 5, 5, #[1, 0, 0, 1, 0]⟩, targetPart11.property _ (by decide +kernel)⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨5, 220, 2, 2, #[0, 0, 0, 0, 2]⟩, targetPart12.property _ (by decide +kernel)⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨5, 220, 2, 2, #[0, 0, 0, 1, 1]⟩, targetPart12.property _ (by decide +kernel)⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨5, 221, 2, 2, #[0, 0, 0, 0, 2]⟩, targetPart13.property _ (by decide +kernel)⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨5, 221, 2, 2, #[0, 0, 2, 0, 0]⟩, targetPart13.property _ (by decide +kernel)⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨5, 221, 3, 3, #[0, 0, 0, 1, 1]⟩, targetPart13.property _ (by decide +kernel)⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨5, 221, 7, 7, #[0, 1, 0, 1, 0]⟩, targetPart13.property _ (by decide +kernel)⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨5, 223, 4, 4, #[0, 0, 0, 0, 2]⟩, targetPart14.property _ (by decide +kernel)⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨5, 223, 6, 6, #[0, 0, 1, 0, 1]⟩, targetPart14.property _ (by decide +kernel)⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨6, 122, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, targetPart15.property _ (by decide +kernel)⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨6, 122, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, targetPart15.property _ (by decide +kernel)⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨6, 246, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, targetPart16.property _ (by decide +kernel)⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨6, 694, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, targetPart17.property _ (by decide +kernel)⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨6, 694, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, targetPart17.property _ (by decide +kernel)⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨6, 700, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, targetPart18.property _ (by decide +kernel)⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨6, 700, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, targetPart18.property _ (by decide +kernel)⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨6, 758, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, targetPart19.property _ (by decide +kernel)⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨6, 760, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, targetPart20.property _ (by decide +kernel)⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨6, 760, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, targetPart20.property _ (by decide +kernel)⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨6, 762, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, targetPart21.property _ (by decide +kernel)⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨6, 762, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, targetPart21.property _ (by decide +kernel)⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨6, 1749, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, targetPart22.property _ (by decide +kernel)⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨6, 1749, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, targetPart22.property _ (by decide +kernel)⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨6, 1780, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, targetPart23.property _ (by decide +kernel)⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨6, 1780, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, targetPart23.property _ (by decide +kernel)⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨6, 1781, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, targetPart24.property _ (by decide +kernel)⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨6, 1781, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, targetPart24.property _ (by decide +kernel)⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨6, 1881, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, targetPart25.property _ (by decide +kernel)⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨6, 1881, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, targetPart25.property _ (by decide +kernel)⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨6, 1883, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, targetPart26.property _ (by decide +kernel)⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨6, 1885, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, targetPart27.property _ (by decide +kernel)⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨6, 1885, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, targetPart27.property _ (by decide +kernel)⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨6, 1887, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, targetPart28.property _ (by decide +kernel)⟩

def pattern0 : Pattern :=
  replayPatternAt 1 ⟨3, (0, 1), (0, 1), #[0, 1, 2]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-481889) 16777216, #[(⟨3, 3, 0, 0, #[0, 1, 2]⟩, 1), (⟨3, 3, 0, 0, #[0, 1, 3]⟩, -1), (⟨4, 13, 2, 2, #[0, 2, 0, 1]⟩, -1), (⟨4, 30, 1, 1, #[0, 0, 1, 2]⟩, -1), (⟨4, 15, 2, 2, #[0, 0, 2, 1]⟩, -1), (⟨4, 31, 1, 1, #[0, 0, 1, 2]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × ReplayPermutation) := [(target1, ⟨#[0, 1, 2], #[0, 1, 2]⟩), (target16, ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩), (target21, ⟨#[0, 3, 2, 1], #[0, 3, 2, 1]⟩), (target23, ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩), (target25, ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowDirectOK pattern0 sizeOK0 2 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 1 ⟨3, (0, 1), (0, 1), #[0, 1, 2]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (1846933) 67108864, #[(⟨3, 3, 0, 0, #[0, 1, 2]⟩, 1), (⟨3, 3, 0, 0, #[0, 2, 2]⟩, -1), (⟨4, 13, 0, 0, #[0, 1, 0, 2]⟩, -1), (⟨4, 30, 1, 1, #[0, 0, 1, 2]⟩, -1), (⟨4, 15, 0, 0, #[0, 1, 0, 2]⟩, -1), (⟨4, 31, 1, 1, #[0, 0, 1, 2]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × ReplayPermutation) := [(target3, ⟨#[0, 1, 2], #[0, 1, 2]⟩), (target11, ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩), (target19, ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩), (target23, ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩), (target25, ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowDirectOK pattern1 sizeOK1 1 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 1 ⟨3, (0, 1), (0, 1), #[0, 1, 2]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-2224939) 33554432, #[(⟨3, 3, 0, 0, #[0, 1, 2]⟩, 1), (⟨3, 3, 0, 0, #[1, 1, 2]⟩, -1), (⟨4, 7, 0, 0, #[0, 1, 0, 2]⟩, -1), (⟨4, 15, 2, 2, #[0, 0, 2, 1]⟩, -1), (⟨4, 15, 0, 0, #[0, 1, 0, 2]⟩, -1), (⟨4, 31, 1, 1, #[0, 0, 1, 2]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × ReplayPermutation) := [(target5, ⟨#[0, 1, 2], #[0, 1, 2]⟩), (target7, ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩), (target19, ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩), (target21, ⟨#[0, 3, 2, 1], #[0, 3, 2, 1]⟩), (target25, ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowDirectOK pattern2 sizeOK2 0 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 1 ⟨3, (0, 1), (0, 1), #[0, 1, 0]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-1650895) 16777216, #[(⟨3, 3, 0, 0, #[0, 1, 0]⟩, 1), (⟨3, 3, 0, 0, #[1, 1, 0]⟩, -1), (⟨4, 7, 0, 0, #[0, 1, 0, 0]⟩, -1), (⟨4, 15, 0, 0, #[0, 1, 0, 0]⟩, -1), (⟨4, 15, 2, 2, #[0, 0, 0, 1]⟩, -1), (⟨4, 31, 1, 1, #[0, 0, 1, 0]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × ReplayPermutation) := [(target4, ⟨#[0, 1, 2], #[0, 1, 2]⟩), (target6, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (target18, ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩), (target20, ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩), (target24, ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩)]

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
  replayPatternAt 1 ⟨3, (0, 1), (0, 1), #[0, 1, 0]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-1477135) 67108864, #[(⟨3, 3, 0, 0, #[0, 1, 0]⟩, 1), (⟨3, 3, 0, 0, #[0, 2, 0]⟩, -1), (⟨4, 13, 0, 0, #[0, 1, 0, 0]⟩, -1), (⟨4, 15, 0, 0, #[0, 1, 0, 0]⟩, -1), (⟨4, 30, 1, 1, #[0, 0, 1, 0]⟩, -1), (⟨4, 31, 1, 1, #[0, 0, 1, 0]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × ReplayPermutation) := [(target2, ⟨#[0, 1, 2], #[0, 1, 2]⟩), (target10, ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩), (target18, ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩), (target22, ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩), (target24, ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowDirectOK pattern4 sizeOK4 1 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 1 ⟨3, (0, 1), (0, 1), #[0, 1, 0]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-2215083) 33554432, #[(⟨3, 3, 0, 0, #[0, 1, 0]⟩, 1), (⟨3, 3, 0, 0, #[0, 1, 1]⟩, -1), (⟨4, 13, 2, 2, #[0, 0, 0, 1]⟩, -1), (⟨4, 15, 2, 2, #[0, 0, 0, 1]⟩, -1), (⟨4, 30, 1, 1, #[0, 0, 1, 0]⟩, -1), (⟨4, 31, 1, 1, #[0, 0, 1, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × ReplayPermutation) := [(target0, ⟨#[0, 1, 2], #[0, 1, 2]⟩), (target13, ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩), (target20, ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩), (target22, ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩), (target24, ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowDirectOK pattern5 sizeOK5 2 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 1), (0, 1), #[0, 0, 0, 2]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-1674313) 67108864, #[(⟨4, 13, 0, 0, #[0, 0, 0, 2]⟩, 1), (⟨4, 13, 0, 0, #[0, 0, 0, 3]⟩, -1), (⟨5, 58, 1, 1, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 1, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 185, 0, 0, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 187, 0, 0, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 220, 2, 2, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 221, 2, 2, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 221, 2, 2, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 223, 4, 4, #[0, 0, 0, 0, 2]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × ReplayPermutation) := [(target8, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (target31, ⟨#[2, 0, 4, 1, 3], #[1, 3, 0, 4, 2]⟩), (target41, ⟨#[1, 0, 4, 3, 2], #[1, 0, 4, 3, 2]⟩), (target37, ⟨#[2, 0, 4, 1, 3], #[1, 3, 0, 4, 2]⟩), (target45, ⟨#[1, 0, 4, 3, 2], #[1, 0, 4, 3, 2]⟩), (target48, ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩), (target50, ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩), (target51, ⟨#[3, 0, 4, 2, 1], #[1, 4, 3, 0, 2]⟩), (target54, ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨13, (0, 1), (0, 1), #[0, 0, 0, 2]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (-222649) 16777216, #[(⟨4, 13, 0, 0, #[0, 0, 0, 2]⟩, 1), (⟨4, 13, 0, 0, #[0, 1, 0, 2]⟩, -1), (⟨5, 29, 0, 0, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 62, 1, 1, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 59, 0, 0, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 187, 0, 0, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 185, 0, 0, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 221, 2, 2, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 187, 0, 0, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 223, 4, 4, #[0, 0, 0, 0, 2]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × ReplayPermutation) := [(target11, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (target27, ⟨#[1, 0, 3, 2, 4], #[1, 0, 3, 2, 4]⟩), (target34, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (target40, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (target44, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (target37, ⟨#[2, 0, 4, 1, 3], #[1, 3, 0, 4, 2]⟩), (target45, ⟨#[1, 0, 4, 3, 2], #[1, 0, 4, 3, 2]⟩), (target51, ⟨#[3, 0, 4, 2, 1], #[1, 4, 3, 0, 2]⟩), (target54, ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowDirectOK pattern7 sizeOK7 1 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 1), (0, 1), #[0, 0, 0, 2]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (547983) 67108864, #[(⟨4, 13, 0, 0, #[0, 0, 0, 2]⟩, 1), (⟨4, 13, 0, 0, #[0, 1, 2, 0]⟩, -1), (⟨5, 29, 0, 0, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 185, 0, 0, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 59, 0, 0, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 187, 0, 0, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 62, 1, 1, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 221, 2, 2, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 187, 0, 0, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 223, 4, 4, #[0, 0, 0, 0, 2]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × ReplayPermutation) := [(target12, ⟨#[1, 0, 3, 2], #[1, 0, 3, 2]⟩), (target26, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (target34, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (target36, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (target44, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (target41, ⟨#[1, 0, 4, 3, 2], #[1, 0, 4, 3, 2]⟩), (target45, ⟨#[1, 0, 4, 3, 2], #[1, 0, 4, 3, 2]⟩), (target50, ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩), (target54, ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨13, (0, 1), (0, 1), #[0, 0, 0, 2]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (-1772723) 67108864, #[(⟨4, 13, 0, 0, #[0, 0, 0, 2]⟩, 1), (⟨4, 13, 0, 0, #[0, 0, 1, 2]⟩, -1), (⟨5, 58, 1, 1, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 220, 2, 2, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 185, 0, 0, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 221, 2, 2, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 62, 1, 1, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 221, 2, 2, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 187, 0, 0, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 223, 4, 4, #[0, 0, 0, 0, 2]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × ReplayPermutation) := [(target9, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (target30, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (target36, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (target40, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (target44, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (target48, ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩), (target50, ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩), (target51, ⟨#[3, 0, 4, 2, 1], #[1, 4, 3, 0, 2]⟩), (target54, ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨13, (0, 3), (0, 3), #[0, 1, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (2070579) 67108864, #[(⟨4, 13, 2, 2, #[0, 1, 0, 1]⟩, 1), (⟨4, 13, 2, 2, #[0, 2, 0, 1]⟩, -1), (⟨5, 29, 4, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 62, 4, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 59, 3, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 187, 5, 5, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 185, 3, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 221, 7, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 187, 3, 3, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 1, 0, 1]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × ReplayPermutation) := [(target16, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (target29, ⟨#[1, 0, 3, 2, 4], #[1, 0, 3, 2, 4]⟩), (target35, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (target42, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (target46, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (target39, ⟨#[2, 0, 4, 1, 3], #[1, 3, 0, 4, 2]⟩), (target47, ⟨#[1, 0, 4, 3, 2], #[1, 0, 4, 3, 2]⟩), (target53, ⟨#[2, 1, 4, 3, 0], #[4, 1, 0, 3, 2]⟩), (target55, ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨13, (0, 3), (0, 3), #[0, 1, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-1406213) 67108864, #[(⟨4, 13, 2, 2, #[0, 1, 0, 1]⟩, 1), (⟨4, 13, 2, 2, #[0, 1, 0, 2]⟩, -1), (⟨5, 58, 1, 1, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 62, 4, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 185, 4, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 5, 5, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 220, 2, 2, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 221, 7, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 221, 3, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 1, 0, 1]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × ReplayPermutation) := [(target14, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (target32, ⟨#[2, 1, 3, 0, 4], #[3, 1, 0, 2, 4]⟩), (target43, ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩), (target39, ⟨#[2, 0, 4, 1, 3], #[1, 3, 0, 4, 2]⟩), (target47, ⟨#[1, 0, 4, 3, 2], #[1, 0, 4, 3, 2]⟩), (target49, ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩), (target52, ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩), (target53, ⟨#[2, 1, 4, 3, 0], #[4, 1, 0, 3, 2]⟩), (target55, ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨13, (0, 3), (0, 3), #[0, 1, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (-1263469) 33554432, #[(⟨4, 13, 2, 2, #[0, 1, 0, 1]⟩, 1), (⟨4, 13, 2, 2, #[1, 1, 0, 1]⟩, -1), (⟨5, 29, 2, 2, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 59, 3, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 185, 4, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 5, 5, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 62, 3, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 187, 3, 3, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 221, 3, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 1, 0, 1]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × ReplayPermutation) := [(target17, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (target28, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (target35, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (target38, ⟨#[0, 3, 1, 4, 2], #[0, 2, 4, 1, 3]⟩), (target46, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (target43, ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩), (target47, ⟨#[1, 0, 4, 3, 2], #[1, 0, 4, 3, 2]⟩), (target52, ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩), (target55, ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨13, (0, 3), (0, 3), #[0, 1, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (825487) 67108864, #[(⟨4, 13, 2, 2, #[0, 1, 0, 1]⟩, 1), (⟨4, 13, 2, 2, #[0, 1, 1, 1]⟩, -1), (⟨5, 58, 3, 3, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 185, 3, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 220, 2, 2, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 221, 7, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 62, 3, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 187, 3, 3, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 221, 3, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 1, 0, 1]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × ReplayPermutation) := [(target15, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (target33, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (target38, ⟨#[0, 3, 1, 4, 2], #[0, 2, 4, 1, 3]⟩), (target42, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (target46, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (target49, ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩), (target52, ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩), (target53, ⟨#[2, 1, 4, 3, 0], #[4, 1, 0, 3, 2]⟩), (target55, ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowDirectOK pattern13 sizeOK13 2 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 3 ⟨58, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (-3185795) 67108864, #[(⟨5, 58, 1, 1, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 58, 1, 1, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 122, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 246, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 694, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 758, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 760, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1881, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × ReplayPermutation) := [(target31, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (target57, ⟨#[1, 0, 2, 4, 3, 5], #[1, 0, 2, 4, 3, 5]⟩), (target58, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (target60, ⟨#[1, 0, 2, 5, 4, 3], #[1, 0, 2, 5, 4, 3]⟩), (target63, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (target64, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (target66, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (target70, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (target72, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (target62, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (target67, ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩), (target69, ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩), (target73, ⟨#[2, 0, 3, 5, 4, 1], #[1, 5, 0, 2, 4, 3]⟩), (target75, ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩), (target76, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (target78, ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩), (target79, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowDirectOK pattern14 sizeOK14 1 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 3 ⟨58, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (1369789) 67108864, #[(⟨5, 58, 1, 1, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 58, 1, 1, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 122, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 246, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 694, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 758, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 760, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × ReplayPermutation) := [(target32, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (target56, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (target58, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (target59, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (target63, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (target61, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (target66, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (target68, ⟨#[0, 4, 1, 2, 5, 3], #[0, 2, 3, 5, 1, 4]⟩), (target72, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (target65, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (target67, ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩), (target71, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (target73, ⟨#[2, 0, 3, 5, 4, 1], #[1, 5, 0, 2, 4, 3]⟩), (target74, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (target76, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (target77, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (target79, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowDirectOK pattern15 sizeOK15 0 witnesses15 row15 = true := by
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 0 row15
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

end EN.Certificate.ReplayDegreeRows.Rows02080
