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
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size5Part004
public import EN.Certificate.ReplayCatalogueKeys.Size6Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows02880

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys0 : List PatternKey := [⟨4, 31, 0, 0, #[1, 2, 0, 0]⟩]

theorem keysOK0 : keys0.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size4.keys31.contains k) = true := by
  decide +kernel

def targetPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys0, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK0 k hk))⟩

def keys1 : List PatternKey := [⟨5, 62, 3, 3, #[0, 1, 0, 0, 1]⟩, ⟨5, 62, 3, 3, #[0, 1, 0, 1, 0]⟩]

theorem keysOK1 : keys1.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys62.contains k) = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK1 k hk))⟩

def keys2 : List PatternKey := [⟨5, 63, 0, 0, #[1, 1, 0, 0, 0]⟩]

theorem keysOK2 : keys2.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys63.contains k) = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK2 k hk))⟩

def keys3 : List PatternKey := [⟨5, 127, 0, 0, #[1, 1, 0, 0, 0]⟩]

theorem keysOK3 : keys3.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys127.contains k) = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys127_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK3 k hk))⟩

def keys4 : List PatternKey := [⟨5, 223, 0, 0, #[1, 1, 0, 0, 0]⟩]

theorem keysOK4 : keys4.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys223.contains k) = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK4 k hk))⟩

def keys5 : List PatternKey := [⟨5, 255, 0, 0, #[1, 1, 0, 0, 0]⟩]

theorem keysOK5 : keys5.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys255.contains k) = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK5 k hk))⟩

def keys6 : List PatternKey := [⟨5, 495, 0, 0, #[1, 1, 0, 0, 0]⟩]

theorem keysOK6 : keys6.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys495.contains k) = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK6 k hk))⟩

def keys7 : List PatternKey := [⟨5, 511, 0, 0, #[1, 1, 0, 0, 0]⟩]

theorem keysOK7 : keys7.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys511.contains k) = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK7 k hk))⟩

def keys8 : List PatternKey := [⟨6, 246, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 246, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 246, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 246, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 246, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 246, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 246, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 246, 4, 7, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK8 : keys8.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys246.contains k) = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys246_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK8 k hk))⟩

def keys9 : List PatternKey := [⟨6, 693, 4, 4, #[0, 0, 1, 0, 0, 0]⟩]

theorem keysOK9 : keys9.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys693.contains k) = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys693_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK9 k hk))⟩

def keys10 : List PatternKey := [⟨6, 701, 4, 4, #[0, 0, 1, 0, 0, 0]⟩]

theorem keysOK10 : keys10.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys701.contains k) = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK10 k hk))⟩

def keys11 : List PatternKey := [⟨6, 762, 4, 4, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK11 : keys11.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys762.contains k) = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK11 k hk))⟩

def keys12 : List PatternKey := [⟨6, 766, 4, 4, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK12 : keys12.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys766.contains k) = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK12 k hk))⟩

def keys13 : List PatternKey := [⟨6, 922, 1, 1, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK13 : keys13.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys922.contains k) = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys922_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK13 k hk))⟩

def keys14 : List PatternKey := [⟨6, 926, 1, 1, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK14 : keys14.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys926.contains k) = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys926_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK14 k hk))⟩

def keys15 : List PatternKey := [⟨6, 954, 9, 9, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK15 : keys15.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys954.contains k) = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys954_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK15 k hk))⟩

def keys16 : List PatternKey := [⟨6, 956, 2, 2, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK16 : keys16.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys956.contains k) = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys956_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK16 k hk))⟩

def keys17 : List PatternKey := [⟨6, 958, 2, 2, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK17 : keys17.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys958.contains k) = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK17 k hk))⟩

def keys18 : List PatternKey := [⟨6, 1751, 4, 4, #[0, 0, 0, 0, 1, 0]⟩]

theorem keysOK18 : keys18.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys1751.contains k) = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK18 k hk))⟩

def keys19 : List PatternKey := [⟨6, 1788, 4, 4, #[0, 0, 1, 0, 0, 0]⟩]

theorem keysOK19 : keys19.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys1788.contains k) = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys1788_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK19 k hk))⟩

def keys20 : List PatternKey := [⟨6, 1789, 4, 4, #[0, 0, 1, 0, 0, 0]⟩]

theorem keysOK20 : keys20.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys1789.contains k) = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK20 k hk))⟩

def keys21 : List PatternKey := [⟨6, 1884, 3, 3, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK21 : keys21.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys1884.contains k) = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys1884_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK21 k hk))⟩

def keys22 : List PatternKey := [⟨6, 1885, 4, 4, #[0, 0, 1, 0, 0, 0]⟩]

theorem keysOK22 : keys22.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys1885.contains k) = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK22 k hk))⟩

def keys23 : List PatternKey := [⟨6, 1916, 3, 3, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK23 : keys23.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys1916.contains k) = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK23 k hk))⟩

def keys24 : List PatternKey := [⟨6, 1917, 4, 4, #[0, 0, 1, 0, 0, 0]⟩]

theorem keysOK24 : keys24.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys1917.contains k) = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys1917_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK24 k hk))⟩

def keys25 : List PatternKey := [⟨6, 2012, 4, 4, #[0, 0, 1, 0, 0, 0]⟩]

theorem keysOK25 : keys25.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys2012.contains k) = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys2012_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK25 k hk))⟩

def keys26 : List PatternKey := [⟨6, 2013, 4, 4, #[0, 0, 1, 0, 0, 0]⟩]

theorem keysOK26 : keys26.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys2013.contains k) = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys2013_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK26 k hk))⟩

def keys27 : List PatternKey := [⟨6, 2014, 8, 8, #[0, 0, 1, 0, 0, 0]⟩]

theorem keysOK27 : keys27.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys2014.contains k) = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK27 k hk))⟩

def keys28 : List PatternKey := [⟨6, 2015, 8, 8, #[0, 0, 1, 0, 0, 0]⟩]

theorem keysOK28 : keys28.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys2015.contains k) = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK28 k hk))⟩

def keys29 : List PatternKey := [⟨7, 502, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 502, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 502, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK29 : sharedTargetsOK_seven (502 : ActiveMask 5) keys29 = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, sharedTargetsOK_seven_sound (502 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK29⟩

def keys30 : List PatternKey := [⟨7, 1006, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 1006, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK30 : sharedTargetsOK_seven (1006 : ActiveMask 5) keys30 = true := by
  decide +kernel

def targetPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys30, sharedTargetsOK_seven_sound (1006 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK30⟩

def keys31 : List PatternKey := [⟨7, 2922, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2922, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK31 : sharedTargetsOK_seven (2922 : ActiveMask 5) keys31 = true := by
  decide +kernel

def targetPart31 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys31, sharedTargetsOK_seven_sound (2922 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK31⟩

def keys32 : List PatternKey := [⟨7, 2926, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2926, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2926, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK32 : sharedTargetsOK_seven (2926 : ActiveMask 5) keys32 = true := by
  decide +kernel

def targetPart32 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys32, sharedTargetsOK_seven_sound (2926 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK32⟩

def keys33 : List PatternKey := [⟨7, 2936, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2936, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2936, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK33 : sharedTargetsOK_seven (2936 : ActiveMask 5) keys33 = true := by
  decide +kernel

def targetPart33 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys33, sharedTargetsOK_seven_sound (2936 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK33⟩

def keys34 : List PatternKey := [⟨7, 2940, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2940, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2940, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK34 : sharedTargetsOK_seven (2940 : ActiveMask 5) keys34 = true := by
  decide +kernel

def targetPart34 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys34, sharedTargetsOK_seven_sound (2940 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK34⟩

def keys35 : List PatternKey := [⟨7, 3054, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3054, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK35 : sharedTargetsOK_seven (3054 : ActiveMask 5) keys35 = true := by
  decide +kernel

def targetPart35 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys35, sharedTargetsOK_seven_sound (3054 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK35⟩

def keys36 : List PatternKey := [⟨7, 3064, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3064, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3064, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK36 : sharedTargetsOK_seven (3064 : ActiveMask 5) keys36 = true := by
  decide +kernel

def targetPart36 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys36, sharedTargetsOK_seven_sound (3064 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK36⟩

def keys37 : List PatternKey := [⟨7, 3066, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3066, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3066, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK37 : sharedTargetsOK_seven (3066 : ActiveMask 5) keys37 = true := by
  decide +kernel

def targetPart37 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys37, sharedTargetsOK_seven_sound (3066 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK37⟩

def keys38 : List PatternKey := [⟨7, 7084, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7084, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK38 : sharedTargetsOK_seven (7084 : ActiveMask 5) keys38 = true := by
  decide +kernel

def targetPart38 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys38, sharedTargetsOK_seven_sound (7084 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK38⟩

def keys39 : List PatternKey := [⟨7, 7086, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7086, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7086, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK39 : sharedTargetsOK_seven (7086 : ActiveMask 5) keys39 = true := by
  decide +kernel

def targetPart39 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys39, sharedTargetsOK_seven_sound (7086 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK39⟩

def keys40 : List PatternKey := [⟨7, 7092, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7092, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7092, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK40 : sharedTargetsOK_seven (7092 : ActiveMask 5) keys40 = true := by
  decide +kernel

def targetPart40 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys40, sharedTargetsOK_seven_sound (7092 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK40⟩

def keys41 : List PatternKey := [⟨7, 7094, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7094, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7094, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK41 : sharedTargetsOK_seven (7094 : ActiveMask 5) keys41 = true := by
  decide +kernel

def targetPart41 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys41, sharedTargetsOK_seven_sound (7094 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK41⟩

def keys42 : List PatternKey := [⟨7, 7150, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7150, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK42 : sharedTargetsOK_seven (7150 : ActiveMask 5) keys42 = true := by
  decide +kernel

def targetPart42 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys42, sharedTargetsOK_seven_sound (7150 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK42⟩

def keys43 : List PatternKey := [⟨7, 7156, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7156, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7156, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK43 : sharedTargetsOK_seven (7156 : ActiveMask 5) keys43 = true := by
  decide +kernel

def targetPart43 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys43, sharedTargetsOK_seven_sound (7156 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK43⟩

def keys44 : List PatternKey := [⟨7, 7158, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7158, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7158, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK44 : sharedTargetsOK_seven (7158 : ActiveMask 5) keys44 = true := by
  decide +kernel

def targetPart44 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys44, sharedTargetsOK_seven_sound (7158 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK44⟩

def keys45 : List PatternKey := [⟨7, 7864, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7864, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK45 : sharedTargetsOK_seven (7864 : ActiveMask 5) keys45 = true := by
  decide +kernel

def targetPart45 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys45, sharedTargetsOK_seven_sound (7864 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK45⟩

def keys46 : List PatternKey := [⟨7, 7866, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7866, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7866, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK46 : sharedTargetsOK_seven (7866 : ActiveMask 5) keys46 = true := by
  decide +kernel

def targetPart46 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys46, sharedTargetsOK_seven_sound (7866 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK46⟩

def keys47 : List PatternKey := [⟨7, 7930, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7930, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK47 : sharedTargetsOK_seven (7930 : ActiveMask 5) keys47 = true := by
  decide +kernel

def targetPart47 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys47, sharedTargetsOK_seven_sound (7930 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK47⟩

def keys48 : List PatternKey := [⟨7, 15276, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15276, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15276, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK48 : sharedTargetsOK_seven (15276 : ActiveMask 5) keys48 = true := by
  decide +kernel

def targetPart48 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys48, sharedTargetsOK_seven_sound (15276 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK48⟩

def keys49 : List PatternKey := [⟨7, 15277, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15277, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15277, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK49 : sharedTargetsOK_seven (15277 : ActiveMask 5) keys49 = true := by
  decide +kernel

def targetPart49 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys49, sharedTargetsOK_seven_sound (15277 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK49⟩

def keys50 : List PatternKey := [⟨7, 15340, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15340, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15340, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK50 : sharedTargetsOK_seven (15340 : ActiveMask 5) keys50 = true := by
  decide +kernel

def targetPart50 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys50, sharedTargetsOK_seven_sound (15340 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK50⟩

def keys51 : List PatternKey := [⟨7, 15341, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15341, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15341, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK51 : sharedTargetsOK_seven (15341 : ActiveMask 5) keys51 = true := by
  decide +kernel

def targetPart51 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys51, sharedTargetsOK_seven_sound (15341 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK51⟩

def keys52 : List PatternKey := [⟨7, 15796, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15796, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK52 : sharedTargetsOK_seven (15796 : ActiveMask 5) keys52 = true := by
  decide +kernel

def targetPart52 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys52, sharedTargetsOK_seven_sound (15796 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK52⟩

def keys53 : List PatternKey := [⟨7, 15797, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15797, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15797, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK53 : sharedTargetsOK_seven (15797 : ActiveMask 5) keys53 = true := by
  decide +kernel

def targetPart53 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys53, sharedTargetsOK_seven_sound (15797 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK53⟩

def keys54 : List PatternKey := [⟨7, 15799, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15799, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK54 : sharedTargetsOK_seven (15799 : ActiveMask 5) keys54 = true := by
  decide +kernel

def targetPart54 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys54, sharedTargetsOK_seven_sound (15799 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK54⟩

def keys55 : List PatternKey := [⟨7, 15804, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15804, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK55 : sharedTargetsOK_seven (15804 : ActiveMask 5) keys55 = true := by
  decide +kernel

def targetPart55 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys55, sharedTargetsOK_seven_sound (15804 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK55⟩

def keys56 : List PatternKey := [⟨7, 15805, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15805, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15805, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK56 : sharedTargetsOK_seven (15805 : ActiveMask 5) keys56 = true := by
  decide +kernel

def targetPart56 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys56, sharedTargetsOK_seven_sound (15805 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK56⟩

def keys57 : List PatternKey := [⟨7, 15807, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15807, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK57 : sharedTargetsOK_seven (15807 : ActiveMask 5) keys57 = true := by
  decide +kernel

def targetPart57 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys57, sharedTargetsOK_seven_sound (15807 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK57⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨4, 31, 0, 0, #[1, 2, 0, 0]⟩, targetPart0.property _ (by decide +kernel)⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨5, 62, 3, 3, #[0, 1, 0, 0, 1]⟩, targetPart1.property _ (by decide +kernel)⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨5, 62, 3, 3, #[0, 1, 0, 1, 0]⟩, targetPart1.property _ (by decide +kernel)⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨5, 63, 0, 0, #[1, 1, 0, 0, 0]⟩, targetPart2.property _ (by decide +kernel)⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨5, 127, 0, 0, #[1, 1, 0, 0, 0]⟩, targetPart3.property _ (by decide +kernel)⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨5, 223, 0, 0, #[1, 1, 0, 0, 0]⟩, targetPart4.property _ (by decide +kernel)⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨5, 255, 0, 0, #[1, 1, 0, 0, 0]⟩, targetPart5.property _ (by decide +kernel)⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨5, 495, 0, 0, #[1, 1, 0, 0, 0]⟩, targetPart6.property _ (by decide +kernel)⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨5, 511, 0, 0, #[1, 1, 0, 0, 0]⟩, targetPart7.property _ (by decide +kernel)⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨6, 246, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, targetPart8.property _ (by decide +kernel)⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨6, 246, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, targetPart8.property _ (by decide +kernel)⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨6, 246, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, targetPart8.property _ (by decide +kernel)⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨6, 246, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, targetPart8.property _ (by decide +kernel)⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨6, 246, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, targetPart8.property _ (by decide +kernel)⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨6, 246, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, targetPart8.property _ (by decide +kernel)⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨6, 246, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, targetPart8.property _ (by decide +kernel)⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨6, 246, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, targetPart8.property _ (by decide +kernel)⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨6, 693, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, targetPart9.property _ (by decide +kernel)⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨6, 701, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, targetPart10.property _ (by decide +kernel)⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨6, 762, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, targetPart11.property _ (by decide +kernel)⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨6, 766, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, targetPart12.property _ (by decide +kernel)⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨6, 922, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, targetPart13.property _ (by decide +kernel)⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨6, 926, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, targetPart14.property _ (by decide +kernel)⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨6, 954, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, targetPart15.property _ (by decide +kernel)⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨6, 956, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, targetPart16.property _ (by decide +kernel)⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨6, 958, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, targetPart17.property _ (by decide +kernel)⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨6, 1751, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, targetPart18.property _ (by decide +kernel)⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨6, 1788, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, targetPart19.property _ (by decide +kernel)⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨6, 1789, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, targetPart20.property _ (by decide +kernel)⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨6, 1884, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, targetPart21.property _ (by decide +kernel)⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨6, 1885, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, targetPart22.property _ (by decide +kernel)⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨6, 1916, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, targetPart23.property _ (by decide +kernel)⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨6, 1917, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, targetPart24.property _ (by decide +kernel)⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨6, 2012, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, targetPart25.property _ (by decide +kernel)⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨6, 2013, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, targetPart26.property _ (by decide +kernel)⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨6, 2014, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, targetPart27.property _ (by decide +kernel)⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨6, 2015, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, targetPart28.property _ (by decide +kernel)⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨7, 502, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _ (by decide +kernel)⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨7, 502, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _ (by decide +kernel)⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨7, 502, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _ (by decide +kernel)⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨7, 1006, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _ (by decide +kernel)⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨7, 1006, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _ (by decide +kernel)⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨7, 2922, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _ (by decide +kernel)⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨7, 2922, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _ (by decide +kernel)⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨7, 2926, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _ (by decide +kernel)⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨7, 2926, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _ (by decide +kernel)⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨7, 2926, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _ (by decide +kernel)⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨7, 2936, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _ (by decide +kernel)⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨7, 2936, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _ (by decide +kernel)⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨7, 2936, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _ (by decide +kernel)⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨7, 2940, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _ (by decide +kernel)⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨7, 2940, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _ (by decide +kernel)⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨7, 2940, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _ (by decide +kernel)⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨7, 3054, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _ (by decide +kernel)⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨7, 3054, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _ (by decide +kernel)⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨7, 3064, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _ (by decide +kernel)⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨7, 3064, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _ (by decide +kernel)⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨7, 3064, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _ (by decide +kernel)⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨7, 3066, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _ (by decide +kernel)⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 3066, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _ (by decide +kernel)⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 3066, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _ (by decide +kernel)⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 7084, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _ (by decide +kernel)⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 7084, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _ (by decide +kernel)⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 7086, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _ (by decide +kernel)⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 7086, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _ (by decide +kernel)⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 7086, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _ (by decide +kernel)⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 7092, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _ (by decide +kernel)⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 7092, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _ (by decide +kernel)⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 7092, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _ (by decide +kernel)⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 7094, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _ (by decide +kernel)⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 7094, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _ (by decide +kernel)⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 7094, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _ (by decide +kernel)⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 7150, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _ (by decide +kernel)⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 7150, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _ (by decide +kernel)⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 7156, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _ (by decide +kernel)⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 7156, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _ (by decide +kernel)⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 7156, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _ (by decide +kernel)⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 7158, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _ (by decide +kernel)⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 7158, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _ (by decide +kernel)⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 7158, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _ (by decide +kernel)⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 7864, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _ (by decide +kernel)⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 7864, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _ (by decide +kernel)⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 7866, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _ (by decide +kernel)⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 7866, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _ (by decide +kernel)⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 7866, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _ (by decide +kernel)⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 7930, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _ (by decide +kernel)⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 7930, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _ (by decide +kernel)⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 15276, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _ (by decide +kernel)⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 15276, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _ (by decide +kernel)⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 15276, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _ (by decide +kernel)⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 15277, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _ (by decide +kernel)⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 15277, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _ (by decide +kernel)⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 15277, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _ (by decide +kernel)⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 15340, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _ (by decide +kernel)⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 15340, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _ (by decide +kernel)⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 15340, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _ (by decide +kernel)⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 15341, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _ (by decide +kernel)⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 15341, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _ (by decide +kernel)⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 15341, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _ (by decide +kernel)⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 15796, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart52.property _ (by decide +kernel)⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 15796, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart52.property _ (by decide +kernel)⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 15797, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart53.property _ (by decide +kernel)⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 15797, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart53.property _ (by decide +kernel)⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 15797, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart53.property _ (by decide +kernel)⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 15799, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart54.property _ (by decide +kernel)⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 15799, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart54.property _ (by decide +kernel)⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 15804, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart55.property _ (by decide +kernel)⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 15804, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart55.property _ (by decide +kernel)⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 15805, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart56.property _ (by decide +kernel)⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 15805, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart56.property _ (by decide +kernel)⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨7, 15805, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart56.property _ (by decide +kernel)⟩

def target111 : VerifiedReplayKey :=
  ⟨⟨7, 15807, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart57.property _ (by decide +kernel)⟩

def target112 : VerifiedReplayKey :=
  ⟨⟨7, 15807, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart57.property _ (by decide +kernel)⟩

def pattern0 : Pattern :=
  replayPatternAt 3 ⟨62, (0, 4), (0, 4), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (665461) 16777216, #[(⟨5, 62, 3, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 62, 3, 3, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 693, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1751, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1788, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1789, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2012, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × ReplayPermutation) := [(target2, ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩), (target17, ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩), (target18, ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩), (target19, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (target20, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (target23, ⟨#[2, 5, 0, 1, 3, 4], #[2, 3, 0, 4, 5, 1]⟩), (target26, ⟨#[0, 4, 1, 2, 5, 3], #[0, 2, 3, 5, 1, 4]⟩), (target27, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (target28, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (target29, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (target30, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (target31, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (target32, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (target33, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (target34, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (target35, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (target36, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowDirectOK pattern0 sizeOK0 2 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK0)

def row1 : WeightedRow := ⟨mkRat (665461) 16777216, #[(⟨5, 62, 3, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 62, 3, 3, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 693, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1751, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1788, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1789, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2012, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

def pattern2 : Pattern :=
  replayPatternAt 3 ⟨62, (0, 4), (0, 4), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-2234535) 33554432, #[(⟨5, 62, 3, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 62, 3, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 922, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1885, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 1916, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1917, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 2012, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × ReplayPermutation) := [(target1, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (target21, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (target22, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (target24, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (target25, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (target29, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (target30, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (target31, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (target32, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (target29, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (target30, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (target31, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (target32, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (target33, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (target34, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (target35, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (target36, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowDirectOK pattern2 sizeOK2 4 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 4 ⟨246, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-11881155) 67108864, #[(⟨6, 246, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 246, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 502, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1006, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3054, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7086, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7150, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7158, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15277, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3064, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7158, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15340, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15799, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15805, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × ReplayPermutation) := [(target13, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (target37, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩), (target40, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (target44, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (target53, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (target44, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (target53, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (target63, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (target72, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (target50, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (target58, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (target69, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (target77, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (target69, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (target77, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (target90, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (target96, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (target57, ⟨#[1, 0, 4, 5, 6, 2, 3], #[1, 0, 5, 6, 2, 3, 4]⟩), (target60, ⟨#[1, 0, 4, 5, 6, 3, 2], #[1, 0, 6, 5, 2, 3, 4]⟩), (target76, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (target79, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (target76, ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩), (target79, ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩), (target95, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (target98, ⟨#[2, 0, 3, 4, 6, 5, 1], #[1, 6, 0, 2, 3, 5, 4]⟩), (target82, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (target85, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (target101, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (target104, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (target101, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (target104, ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩), (target108, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (target111, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨246, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-5837395) 67108864, #[(⟨6, 246, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 246, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 502, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1006, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3054, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7086, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7150, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3064, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7158, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15340, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7158, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15277, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15799, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15805, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × ReplayPermutation) := [(target12, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (target39, ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 4, 6]⟩), (target40, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (target46, ⟨#[1, 0, 2, 4, 6, 5, 3], #[1, 0, 2, 6, 3, 5, 4]⟩), (target53, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (target46, ⟨#[1, 0, 4, 2, 6, 5, 3], #[1, 0, 3, 6, 2, 5, 4]⟩), (target53, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (target65, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (target72, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (target55, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (target58, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (target74, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (target77, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (target74, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (target77, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (target93, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (target96, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (target52, ⟨#[1, 0, 4, 5, 6, 2, 3], #[1, 0, 5, 6, 2, 3, 4]⟩), (target60, ⟨#[1, 0, 4, 5, 6, 3, 2], #[1, 0, 6, 5, 2, 3, 4]⟩), (target71, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (target79, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (target71, ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩), (target79, ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩), (target92, ⟨#[2, 0, 3, 4, 6, 5, 1], #[1, 6, 0, 2, 3, 5, 4]⟩), (target98, ⟨#[2, 0, 3, 4, 6, 5, 1], #[1, 6, 0, 2, 3, 5, 4]⟩), (target84, ⟨#[1, 0, 5, 6, 4, 3, 2], #[1, 0, 6, 5, 4, 2, 3]⟩), (target85, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (target103, ⟨#[2, 0, 3, 5, 6, 4, 1], #[1, 6, 0, 2, 5, 3, 4]⟩), (target104, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (target103, ⟨#[2, 0, 5, 3, 6, 4, 1], #[1, 6, 0, 3, 5, 2, 4]⟩), (target104, ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩), (target110, ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩), (target111, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨246, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-5201673) 67108864, #[(⟨6, 246, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 246, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2922, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3054, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7084, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7150, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15796, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × ReplayPermutation) := [(target11, ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩), (target42, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (target44, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (target46, ⟨#[1, 0, 2, 4, 6, 5, 3], #[1, 0, 2, 6, 3, 5, 4]⟩), (target53, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (target61, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (target63, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (target65, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (target72, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (target66, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (target69, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (target74, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (target77, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (target87, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (target90, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (target93, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (target96, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (target68, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (target76, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (target71, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (target79, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (target89, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (target95, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (target92, ⟨#[2, 0, 3, 4, 6, 5, 1], #[1, 6, 0, 2, 3, 5, 4]⟩), (target98, ⟨#[2, 0, 3, 4, 6, 5, 1], #[1, 6, 0, 2, 3, 5, 4]⟩), (target99, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (target101, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (target103, ⟨#[2, 0, 3, 5, 6, 4, 1], #[1, 6, 0, 2, 5, 3, 4]⟩), (target104, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (target106, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (target108, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (target110, ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩), (target111, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowDirectOK pattern5 sizeOK5 2 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK5)

def row6 : WeightedRow := ⟨mkRat (-5201673) 67108864, #[(⟨6, 246, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 246, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2922, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3054, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7084, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7150, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15796, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

def pattern7 : Pattern :=
  replayPatternAt 4 ⟨246, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (-2584109) 67108864, #[(⟨6, 246, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 246, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2936, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3064, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7094, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7156, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7158, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15276, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15796, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15797, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15797, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15799, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15804, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × ReplayPermutation) := [(target10, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (target47, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (target50, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (target55, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (target58, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (target66, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (target69, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (target74, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (target77, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (target66, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (target69, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (target74, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (target77, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (target87, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (target90, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (target93, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (target96, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (target80, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (target82, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (target84, ⟨#[1, 0, 5, 6, 4, 3, 2], #[1, 0, 6, 5, 4, 2, 3]⟩), (target85, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (target99, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (target101, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (target103, ⟨#[2, 0, 3, 5, 6, 4, 1], #[1, 6, 0, 2, 5, 3, 4]⟩), (target104, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (target99, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (target101, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (target103, ⟨#[2, 0, 5, 3, 6, 4, 1], #[1, 6, 0, 3, 5, 2, 4]⟩), (target104, ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩), (target106, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (target108, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (target110, ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩), (target111, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowDirectOK pattern7 sizeOK7 4 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 4 ⟨246, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (3183877) 67108864, #[(⟨6, 246, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 246, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2936, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3064, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7156, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7094, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7158, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15276, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15796, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15797, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15797, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15799, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15804, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × ReplayPermutation) := [(target9, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (target49, ⟨#[1, 0, 4, 5, 6, 2, 3], #[1, 0, 5, 6, 2, 3, 4]⟩), (target57, ⟨#[1, 0, 4, 5, 6, 2, 3], #[1, 0, 5, 6, 2, 3, 4]⟩), (target52, ⟨#[1, 0, 4, 5, 6, 2, 3], #[1, 0, 5, 6, 2, 3, 4]⟩), (target60, ⟨#[1, 0, 4, 5, 6, 3, 2], #[1, 0, 6, 5, 2, 3, 4]⟩), (target68, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (target76, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (target71, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (target79, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (target68, ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩), (target76, ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩), (target71, ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩), (target79, ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩), (target89, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (target95, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (target92, ⟨#[2, 0, 3, 4, 6, 5, 1], #[1, 6, 0, 2, 3, 5, 4]⟩), (target98, ⟨#[2, 0, 3, 4, 6, 5, 1], #[1, 6, 0, 2, 3, 5, 4]⟩), (target80, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (target82, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (target84, ⟨#[1, 0, 5, 6, 4, 3, 2], #[1, 0, 6, 5, 4, 2, 3]⟩), (target85, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (target99, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (target101, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (target103, ⟨#[2, 0, 3, 5, 6, 4, 1], #[1, 6, 0, 2, 5, 3, 4]⟩), (target104, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (target99, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (target101, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (target103, ⟨#[2, 0, 5, 3, 6, 4, 1], #[1, 6, 0, 3, 5, 2, 4]⟩), (target104, ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩), (target106, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (target108, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (target110, ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩), (target111, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowDirectOK pattern8 sizeOK8 5 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  replayPatternAt 4 ⟨246, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (977279) 33554432, #[(⟨6, 246, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 246, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 502, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1006, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3054, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7086, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7150, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7094, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7158, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 15277, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3064, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15340, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15799, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15805, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × ReplayPermutation) := [(target16, ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩), (target38, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩), (target41, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (target45, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (target54, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (target45, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (target54, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (target64, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (target73, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (target51, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (target59, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (target70, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (target78, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (target70, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (target78, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (target91, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (target97, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (target56, ⟨#[1, 0, 4, 5, 6, 2, 3], #[1, 0, 5, 6, 2, 3, 4]⟩), (target59, ⟨#[1, 0, 4, 5, 6, 3, 2], #[1, 0, 6, 5, 2, 3, 4]⟩), (target75, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (target78, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (target75, ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩), (target78, ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩), (target94, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (target97, ⟨#[2, 0, 3, 4, 6, 5, 1], #[1, 6, 0, 2, 3, 5, 4]⟩), (target83, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (target86, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (target102, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (target105, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (target102, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (target105, ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩), (target109, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (target112, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowDirectOK pattern9 sizeOK9 0 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 4 ⟨246, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (977279) 33554432, #[(⟨6, 246, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 246, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 502, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1006, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3054, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7086, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7150, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3064, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7156, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7158, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 15340, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2940, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15277, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15799, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15805, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × ReplayPermutation) := [(target16, ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩), (target38, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩), (target41, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (target45, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (target54, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (target45, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (target54, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (target64, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (target73, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (target51, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (target59, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (target70, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (target78, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (target70, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (target78, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (target91, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (target97, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (target56, ⟨#[1, 0, 4, 5, 6, 2, 3], #[1, 0, 5, 6, 2, 3, 4]⟩), (target59, ⟨#[1, 0, 4, 5, 6, 3, 2], #[1, 0, 6, 5, 2, 3, 4]⟩), (target75, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (target78, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (target75, ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩), (target78, ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩), (target94, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (target97, ⟨#[2, 0, 3, 4, 6, 5, 1], #[1, 6, 0, 2, 3, 5, 4]⟩), (target83, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (target86, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (target102, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (target105, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (target102, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (target105, ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩), (target109, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (target112, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowDirectOK pattern10 sizeOK10 0 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 4 ⟨246, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-16426957) 67108864, #[(⟨6, 246, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 246, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2922, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3054, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7084, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7150, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7094, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7156, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7158, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15276, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15277, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15340, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15341, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15796, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15799, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15807, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × ReplayPermutation) := [(target15, ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩), (target43, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (target45, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (target45, ⟨#[1, 0, 2, 4, 6, 5, 3], #[1, 0, 2, 6, 3, 5, 4]⟩), (target54, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (target62, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (target64, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (target64, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (target73, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (target67, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (target70, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (target75, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (target78, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (target88, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (target91, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (target94, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (target97, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (target67, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (target75, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (target70, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (target78, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (target88, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (target94, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (target91, ⟨#[2, 0, 3, 4, 6, 5, 1], #[1, 6, 0, 2, 3, 5, 4]⟩), (target97, ⟨#[2, 0, 3, 4, 6, 5, 1], #[1, 6, 0, 2, 3, 5, 4]⟩), (target100, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (target102, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (target102, ⟨#[2, 0, 3, 5, 6, 4, 1], #[1, 6, 0, 2, 5, 3, 4]⟩), (target105, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (target107, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (target109, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (target109, ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩), (target112, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowDirectOK pattern11 sizeOK11 2 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK11)

def row12 : WeightedRow := ⟨mkRat (-16426957) 67108864, #[(⟨6, 246, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 246, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2922, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3054, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7084, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7150, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7094, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7156, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7158, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15276, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15277, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15340, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15341, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15796, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15799, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15807, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

def pattern13 : Pattern :=
  replayPatternAt 4 ⟨246, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (840855) 8388608, #[(⟨6, 246, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 246, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2936, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3064, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7094, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7156, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7158, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15276, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7930, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15796, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15797, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 15799, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15804, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15807, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × ReplayPermutation) := [(target14, ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩), (target48, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (target51, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (target56, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (target59, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (target67, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (target70, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (target75, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (target78, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (target67, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (target70, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (target75, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (target78, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (target88, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (target91, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (target94, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (target97, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (target81, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (target83, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (target83, ⟨#[1, 0, 5, 6, 4, 3, 2], #[1, 0, 6, 5, 4, 2, 3]⟩), (target86, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (target100, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (target102, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (target102, ⟨#[2, 0, 3, 5, 6, 4, 1], #[1, 6, 0, 2, 5, 3, 4]⟩), (target105, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (target100, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (target102, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (target102, ⟨#[2, 0, 5, 3, 6, 4, 1], #[1, 6, 0, 3, 5, 2, 4]⟩), (target105, ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩), (target107, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (target109, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (target109, ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩), (target112, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowDirectOK pattern13 sizeOK13 4 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 4 ⟨246, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (840855) 8388608, #[(⟨6, 246, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 246, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2936, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3064, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7156, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7094, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7158, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15276, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7930, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15796, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15797, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 15799, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15804, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15807, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × ReplayPermutation) := [(target14, ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩), (target48, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (target51, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (target56, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (target59, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (target67, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (target70, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (target75, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (target78, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (target67, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (target70, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (target75, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (target78, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (target88, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (target91, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (target94, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (target97, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (target81, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (target83, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (target83, ⟨#[1, 0, 5, 6, 4, 3, 2], #[1, 0, 6, 5, 4, 2, 3]⟩), (target86, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (target100, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (target102, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (target102, ⟨#[2, 0, 3, 5, 6, 4, 1], #[1, 6, 0, 2, 5, 3, 4]⟩), (target105, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (target100, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (target102, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (target102, ⟨#[2, 0, 5, 3, 6, 4, 1], #[1, 6, 0, 3, 5, 2, 4]⟩), (target105, ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩), (target107, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (target109, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (target109, ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩), (target112, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowDirectOK pattern14 sizeOK14 4 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 1), (0, 1), #[1, 1, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-864435) 67108864, #[(⟨4, 31, 0, 0, #[1, 1, 0, 0]⟩, 1), (⟨4, 31, 0, 0, #[1, 2, 0, 0]⟩, -1), (⟨5, 63, 0, 0, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 127, 0, 0, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[1, 1, 0, 0, 0]⟩, -2), (⟨5, 255, 0, 0, #[1, 1, 0, 0, 0]⟩, -2), (⟨5, 495, 0, 0, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 511, 0, 0, #[1, 1, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × ReplayPermutation) := [(target0, ⟨#[1, 0, 2, 3], #[1, 0, 2, 3]⟩), (target3, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (target4, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (target5, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (target6, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (target5, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩), (target6, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩), (target7, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (target8, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩)]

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

end EN.Certificate.ReplayDegreeRows.Rows02880
