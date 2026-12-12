module

public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeDirect
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size6Part004
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows03088

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys0 : List PatternKey := [⟨5, 126, 1, 5, #[0, 1, 0, 0, 1]⟩, ⟨5, 126, 1, 5, #[0, 1, 0, 1, 0]⟩, ⟨5, 126, 1, 5, #[0, 1, 1, 0, 0]⟩, ⟨5, 126, 1, 5, #[0, 2, 0, 0, 0]⟩, ⟨5, 126, 1, 5, #[1, 1, 0, 0, 0]⟩]

theorem keysOK0 : keys0.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys126.contains k) = true := by
  decide +kernel

def targetPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys0, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys126_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK0 k hk))⟩

def keys1 : List PatternKey := [⟨6, 254, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 254, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 254, 1, 6, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 254, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 254, 1, 6, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 254, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 254, 1, 6, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 254, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 254, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 254, 4, 4, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK1 : keys1.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys254.contains k) = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys254_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK1 k hk))⟩

def keys2 : List PatternKey := [⟨6, 510, 1, 6, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK2 : keys2.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys510.contains k) = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys510_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK2 k hk))⟩

def keys3 : List PatternKey := [⟨6, 954, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 954, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 954, 3, 8, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK3 : keys3.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys954.contains k) = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys954_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK3 k hk))⟩

def keys4 : List PatternKey := [⟨6, 958, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 958, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 958, 3, 5, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 958, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 958, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 958, 3, 8, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK4 : keys4.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys958.contains k) = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK4 k hk))⟩

def keys5 : List PatternKey := [⟨6, 1022, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 1022, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 1022, 3, 8, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK5 : keys5.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys1022.contains k) = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys1022_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK5 k hk))⟩

def keys6 : List PatternKey := [⟨6, 2012, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 2012, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 2012, 2, 8, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK6 : keys6.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys2012.contains k) = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys2012_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK6 k hk))⟩

def keys7 : List PatternKey := [⟨6, 2014, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 2014, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 2014, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 2014, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 2014, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 2014, 4, 6, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK7 : keys7.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys2014.contains k) = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK7 k hk))⟩

def keys8 : List PatternKey := [⟨6, 2046, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 2046, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 2046, 2, 8, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK8 : sharedTargetsOK (2046 : ActiveMask 4) keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, sharedTargetsOK_sound (2046 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK8⟩

def keys9 : List PatternKey := [⟨6, 4060, 2, 7, #[0, 0, 0, 0, 1, 0]⟩]

theorem keysOK9 : sharedTargetsOK (4060 : ActiveMask 4) keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, sharedTargetsOK_sound (4060 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK9⟩

def keys10 : List PatternKey := [⟨6, 4061, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 4061, 2, 10, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK10 : sharedTargetsOK (4061 : ActiveMask 4) keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, sharedTargetsOK_sound (4061 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK10⟩

def keys11 : List PatternKey := [⟨6, 4063, 6, 10, #[0, 0, 1, 0, 0, 0]⟩]

theorem keysOK11 : sharedTargetsOK (4063 : ActiveMask 4) keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, sharedTargetsOK_sound (4063 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK11⟩

def keys12 : List PatternKey := [⟨7, 510, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 510, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK12 : sharedTargetsOK_seven (510 : ActiveMask 5) keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, sharedTargetsOK_seven_sound (510 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK12⟩

def keys13 : List PatternKey := [⟨7, 1006, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 1006, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK13 : sharedTargetsOK_seven (1006 : ActiveMask 5) keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, sharedTargetsOK_seven_sound (1006 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK13⟩

def keys14 : List PatternKey := [⟨7, 1022, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 1022, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK14 : sharedTargetsOK_seven (1022 : ActiveMask 5) keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, sharedTargetsOK_seven_sound (1022 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK14⟩

def keys15 : List PatternKey := [⟨7, 2938, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2938, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2938, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2938, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK15 : sharedTargetsOK_seven (2938 : ActiveMask 5) keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, sharedTargetsOK_seven_sound (2938 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK15⟩

def keys16 : List PatternKey := [⟨7, 2942, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2942, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2942, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2942, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK16 : sharedTargetsOK_seven (2942 : ActiveMask 5) keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, sharedTargetsOK_seven_sound (2942 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK16⟩

def keys17 : List PatternKey := [⟨7, 3066, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3066, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3066, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3066, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK17 : sharedTargetsOK_seven (3066 : ActiveMask 5) keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, sharedTargetsOK_seven_sound (3066 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK17⟩

def keys18 : List PatternKey := [⟨7, 3070, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3070, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3070, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3070, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK18 : sharedTargetsOK_seven (3070 : ActiveMask 5) keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, sharedTargetsOK_seven_sound (3070 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK18⟩

def keys19 : List PatternKey := [⟨7, 3898, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3898, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK19 : sharedTargetsOK_seven (3898 : ActiveMask 5) keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, sharedTargetsOK_seven_sound (3898 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK19⟩

def keys20 : List PatternKey := [⟨7, 3902, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3902, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3902, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : sharedTargetsOK_seven (3902 : ActiveMask 5) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, sharedTargetsOK_seven_sound (3902 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK20⟩

def keys21 : List PatternKey := [⟨7, 3964, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3964, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3964, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : sharedTargetsOK_seven (3964 : ActiveMask 5) keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, sharedTargetsOK_seven_sound (3964 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK21⟩

def keys22 : List PatternKey := [⟨7, 3966, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3966, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3966, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : sharedTargetsOK_seven (3966 : ActiveMask 5) keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, sharedTargetsOK_seven_sound (3966 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK22⟩

def keys23 : List PatternKey := [⟨7, 7100, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7100, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7100, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7100, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : sharedTargetsOK_seven (7100 : ActiveMask 5) keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, sharedTargetsOK_seven_sound (7100 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK23⟩

def keys24 : List PatternKey := [⟨7, 7102, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7102, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7102, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7102, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK24 : sharedTargetsOK_seven (7102 : ActiveMask 5) keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, sharedTargetsOK_seven_sound (7102 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK24⟩

def keys25 : List PatternKey := [⟨7, 7164, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7164, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7164, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7164, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK25 : sharedTargetsOK_seven (7164 : ActiveMask 5) keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, sharedTargetsOK_seven_sound (7164 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK25⟩

def keys26 : List PatternKey := [⟨7, 7166, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7166, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7166, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7166, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK26 : sharedTargetsOK_seven (7166 : ActiveMask 5) keys26 = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, sharedTargetsOK_seven_sound (7166 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK26⟩

def keys27 : List PatternKey := [⟨7, 7868, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7868, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7868, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7868, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7868, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7868, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK27 : sharedTargetsOK_seven (7868 : ActiveMask 5) keys27 = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, sharedTargetsOK_seven_sound (7868 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK27⟩

def keys28 : List PatternKey := [⟨7, 7870, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7870, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7870, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7870, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7870, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7870, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK28 : sharedTargetsOK_seven (7870 : ActiveMask 5) keys28 = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, sharedTargetsOK_seven_sound (7870 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK28⟩

def keys29 : List PatternKey := [⟨7, 7932, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7932, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7932, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7932, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7932, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7932, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK29 : sharedTargetsOK_seven (7932 : ActiveMask 5) keys29 = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, sharedTargetsOK_seven_sound (7932 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK29⟩

def keys30 : List PatternKey := [⟨7, 7934, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7934, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7934, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7934, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7934, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7934, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK30 : sharedTargetsOK_seven (7934 : ActiveMask 5) keys30 = true := by
  decide +kernel

def targetPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys30, sharedTargetsOK_seven_sound (7934 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK30⟩

def keys31 : List PatternKey := [⟨7, 15292, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15292, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK31 : sharedTargetsOK_seven (15292 : ActiveMask 5) keys31 = true := by
  decide +kernel

def targetPart31 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys31, sharedTargetsOK_seven_sound (15292 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK31⟩

def keys32 : List PatternKey := [⟨7, 15293, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15293, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK32 : sharedTargetsOK_seven (15293 : ActiveMask 5) keys32 = true := by
  decide +kernel

def targetPart32 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys32, sharedTargetsOK_seven_sound (15293 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK32⟩

def keys33 : List PatternKey := [⟨7, 15356, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15356, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK33 : sharedTargetsOK_seven (15356 : ActiveMask 5) keys33 = true := by
  decide +kernel

def targetPart33 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys33, sharedTargetsOK_seven_sound (15356 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK33⟩

def keys34 : List PatternKey := [⟨7, 15357, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15357, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK34 : sharedTargetsOK_seven (15357 : ActiveMask 5) keys34 = true := by
  decide +kernel

def targetPart34 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys34, sharedTargetsOK_seven_sound (15357 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK34⟩

def keys35 : List PatternKey := [⟨7, 15804, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15804, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15804, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15804, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15804, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15804, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK35 : sharedTargetsOK_seven (15804 : ActiveMask 5) keys35 = true := by
  decide +kernel

def targetPart35 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys35, sharedTargetsOK_seven_sound (15804 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK35⟩

def keys36 : List PatternKey := [⟨7, 15805, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15805, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15805, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15805, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15805, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15805, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK36 : sharedTargetsOK_seven (15805 : ActiveMask 5) keys36 = true := by
  decide +kernel

def targetPart36 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys36, sharedTargetsOK_seven_sound (15805 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK36⟩

def keys37 : List PatternKey := [⟨7, 15868, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15868, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15868, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15868, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15868, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15868, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK37 : sharedTargetsOK_seven (15868 : ActiveMask 5) keys37 = true := by
  decide +kernel

def targetPart37 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys37, sharedTargetsOK_seven_sound (15868 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK37⟩

def keys38 : List PatternKey := [⟨7, 15869, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15869, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15869, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15869, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15869, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15869, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK38 : sharedTargetsOK_seven (15869 : ActiveMask 5) keys38 = true := by
  decide +kernel

def targetPart38 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys38, sharedTargetsOK_seven_sound (15869 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK38⟩

def keys39 : List PatternKey := [⟨7, 16316, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16316, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16316, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK39 : sharedTargetsOK_seven (16316 : ActiveMask 5) keys39 = true := by
  decide +kernel

def targetPart39 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys39, sharedTargetsOK_seven_sound (16316 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK39⟩

def keys40 : List PatternKey := [⟨7, 16317, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16317, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16317, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK40 : sharedTargetsOK_seven (16317 : ActiveMask 5) keys40 = true := by
  decide +kernel

def targetPart40 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys40, sharedTargetsOK_seven_sound (16317 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK40⟩

def keys41 : List PatternKey := [⟨7, 16318, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16318, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16318, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK41 : sharedTargetsOK_seven (16318 : ActiveMask 5) keys41 = true := by
  decide +kernel

def targetPart41 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys41, sharedTargetsOK_seven_sound (16318 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK41⟩

def keys42 : List PatternKey := [⟨7, 16319, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16319, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16319, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK42 : sharedTargetsOK_seven (16319 : ActiveMask 5) keys42 = true := by
  decide +kernel

def targetPart42 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys42, sharedTargetsOK_seven_sound (16319 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK42⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨5, 126, 1, 5, #[0, 1, 0, 0, 1]⟩, targetPart0.property _ (by decide +kernel)⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨5, 126, 1, 5, #[0, 1, 0, 1, 0]⟩, targetPart0.property _ (by decide +kernel)⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨5, 126, 1, 5, #[0, 1, 1, 0, 0]⟩, targetPart0.property _ (by decide +kernel)⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨5, 126, 1, 5, #[0, 2, 0, 0, 0]⟩, targetPart0.property _ (by decide +kernel)⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨5, 126, 1, 5, #[1, 1, 0, 0, 0]⟩, targetPart0.property _ (by decide +kernel)⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨6, 254, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, targetPart1.property _ (by decide +kernel)⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨6, 254, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, targetPart1.property _ (by decide +kernel)⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨6, 254, 1, 6, #[0, 0, 0, 0, 1, 0]⟩, targetPart1.property _ (by decide +kernel)⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨6, 254, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, targetPart1.property _ (by decide +kernel)⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨6, 254, 1, 6, #[0, 0, 1, 0, 0, 0]⟩, targetPart1.property _ (by decide +kernel)⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨6, 254, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, targetPart1.property _ (by decide +kernel)⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨6, 254, 1, 6, #[1, 0, 0, 0, 0, 0]⟩, targetPart1.property _ (by decide +kernel)⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨6, 254, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, targetPart1.property _ (by decide +kernel)⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨6, 254, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, targetPart1.property _ (by decide +kernel)⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨6, 254, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, targetPart1.property _ (by decide +kernel)⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨6, 510, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, targetPart2.property _ (by decide +kernel)⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨6, 954, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, targetPart3.property _ (by decide +kernel)⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨6, 954, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, targetPart3.property _ (by decide +kernel)⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨6, 954, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, targetPart3.property _ (by decide +kernel)⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨6, 958, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, targetPart4.property _ (by decide +kernel)⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨6, 958, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, targetPart4.property _ (by decide +kernel)⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨6, 958, 3, 5, #[0, 1, 0, 0, 0, 0]⟩, targetPart4.property _ (by decide +kernel)⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨6, 958, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, targetPart4.property _ (by decide +kernel)⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨6, 958, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, targetPart4.property _ (by decide +kernel)⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨6, 958, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, targetPart4.property _ (by decide +kernel)⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨6, 1022, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, targetPart5.property _ (by decide +kernel)⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨6, 1022, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, targetPart5.property _ (by decide +kernel)⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨6, 1022, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, targetPart5.property _ (by decide +kernel)⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨6, 2012, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, targetPart6.property _ (by decide +kernel)⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨6, 2012, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, targetPart6.property _ (by decide +kernel)⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨6, 2012, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, targetPart6.property _ (by decide +kernel)⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨6, 2014, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, targetPart7.property _ (by decide +kernel)⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨6, 2014, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, targetPart7.property _ (by decide +kernel)⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨6, 2014, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, targetPart7.property _ (by decide +kernel)⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨6, 2014, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, targetPart7.property _ (by decide +kernel)⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨6, 2014, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, targetPart7.property _ (by decide +kernel)⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨6, 2014, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, targetPart7.property _ (by decide +kernel)⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨6, 2046, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, targetPart8.property _ (by decide +kernel)⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨6, 2046, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, targetPart8.property _ (by decide +kernel)⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨6, 2046, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, targetPart8.property _ (by decide +kernel)⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨6, 4060, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, targetPart9.property _ (by decide +kernel)⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨6, 4061, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, targetPart10.property _ (by decide +kernel)⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨6, 4061, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, targetPart10.property _ (by decide +kernel)⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨6, 4063, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, targetPart11.property _ (by decide +kernel)⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨7, 510, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _ (by decide +kernel)⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨7, 510, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _ (by decide +kernel)⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨7, 1006, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _ (by decide +kernel)⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨7, 1006, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _ (by decide +kernel)⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨7, 1022, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _ (by decide +kernel)⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨7, 1022, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _ (by decide +kernel)⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨7, 2938, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _ (by decide +kernel)⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨7, 2938, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _ (by decide +kernel)⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨7, 2938, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _ (by decide +kernel)⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨7, 2938, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _ (by decide +kernel)⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨7, 2942, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _ (by decide +kernel)⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨7, 2942, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _ (by decide +kernel)⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨7, 2942, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _ (by decide +kernel)⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨7, 2942, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _ (by decide +kernel)⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨7, 3066, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _ (by decide +kernel)⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 3066, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _ (by decide +kernel)⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 3066, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _ (by decide +kernel)⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 3066, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _ (by decide +kernel)⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 3070, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _ (by decide +kernel)⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 3070, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _ (by decide +kernel)⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 3070, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _ (by decide +kernel)⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 3070, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _ (by decide +kernel)⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 3898, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _ (by decide +kernel)⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 3898, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _ (by decide +kernel)⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 3902, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _ (by decide +kernel)⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 3902, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _ (by decide +kernel)⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 3902, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _ (by decide +kernel)⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 3964, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _ (by decide +kernel)⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 3964, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _ (by decide +kernel)⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 3964, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _ (by decide +kernel)⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 3966, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _ (by decide +kernel)⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 3966, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _ (by decide +kernel)⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 3966, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _ (by decide +kernel)⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 7100, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _ (by decide +kernel)⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 7100, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _ (by decide +kernel)⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 7100, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _ (by decide +kernel)⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 7100, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _ (by decide +kernel)⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 7102, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _ (by decide +kernel)⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 7102, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _ (by decide +kernel)⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 7102, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _ (by decide +kernel)⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 7102, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _ (by decide +kernel)⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 7164, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _ (by decide +kernel)⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 7164, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _ (by decide +kernel)⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 7164, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _ (by decide +kernel)⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 7164, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _ (by decide +kernel)⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 7166, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _ (by decide +kernel)⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 7166, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _ (by decide +kernel)⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 7166, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _ (by decide +kernel)⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 7166, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _ (by decide +kernel)⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 7868, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _ (by decide +kernel)⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 7868, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _ (by decide +kernel)⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 7868, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _ (by decide +kernel)⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 7868, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _ (by decide +kernel)⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 7868, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _ (by decide +kernel)⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 7868, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _ (by decide +kernel)⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 7870, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _ (by decide +kernel)⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 7870, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _ (by decide +kernel)⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 7870, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _ (by decide +kernel)⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 7870, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _ (by decide +kernel)⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 7870, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _ (by decide +kernel)⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 7870, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _ (by decide +kernel)⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 7932, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _ (by decide +kernel)⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 7932, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _ (by decide +kernel)⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 7932, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _ (by decide +kernel)⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 7932, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _ (by decide +kernel)⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 7932, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _ (by decide +kernel)⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨7, 7932, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _ (by decide +kernel)⟩

def target111 : VerifiedReplayKey :=
  ⟨⟨7, 7934, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _ (by decide +kernel)⟩

def target112 : VerifiedReplayKey :=
  ⟨⟨7, 7934, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _ (by decide +kernel)⟩

def target113 : VerifiedReplayKey :=
  ⟨⟨7, 7934, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _ (by decide +kernel)⟩

def target114 : VerifiedReplayKey :=
  ⟨⟨7, 7934, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _ (by decide +kernel)⟩

def target115 : VerifiedReplayKey :=
  ⟨⟨7, 7934, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _ (by decide +kernel)⟩

def target116 : VerifiedReplayKey :=
  ⟨⟨7, 7934, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _ (by decide +kernel)⟩

def target117 : VerifiedReplayKey :=
  ⟨⟨7, 15292, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _ (by decide +kernel)⟩

def target118 : VerifiedReplayKey :=
  ⟨⟨7, 15292, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _ (by decide +kernel)⟩

def target119 : VerifiedReplayKey :=
  ⟨⟨7, 15293, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _ (by decide +kernel)⟩

def target120 : VerifiedReplayKey :=
  ⟨⟨7, 15293, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _ (by decide +kernel)⟩

def target121 : VerifiedReplayKey :=
  ⟨⟨7, 15356, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _ (by decide +kernel)⟩

def target122 : VerifiedReplayKey :=
  ⟨⟨7, 15356, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _ (by decide +kernel)⟩

def target123 : VerifiedReplayKey :=
  ⟨⟨7, 15357, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _ (by decide +kernel)⟩

def target124 : VerifiedReplayKey :=
  ⟨⟨7, 15357, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _ (by decide +kernel)⟩

def target125 : VerifiedReplayKey :=
  ⟨⟨7, 15804, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _ (by decide +kernel)⟩

def target126 : VerifiedReplayKey :=
  ⟨⟨7, 15804, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _ (by decide +kernel)⟩

def target127 : VerifiedReplayKey :=
  ⟨⟨7, 15804, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _ (by decide +kernel)⟩

def target128 : VerifiedReplayKey :=
  ⟨⟨7, 15804, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _ (by decide +kernel)⟩

def target129 : VerifiedReplayKey :=
  ⟨⟨7, 15804, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _ (by decide +kernel)⟩

def target130 : VerifiedReplayKey :=
  ⟨⟨7, 15804, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _ (by decide +kernel)⟩

def target131 : VerifiedReplayKey :=
  ⟨⟨7, 15805, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _ (by decide +kernel)⟩

def target132 : VerifiedReplayKey :=
  ⟨⟨7, 15805, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _ (by decide +kernel)⟩

def target133 : VerifiedReplayKey :=
  ⟨⟨7, 15805, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _ (by decide +kernel)⟩

def target134 : VerifiedReplayKey :=
  ⟨⟨7, 15805, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _ (by decide +kernel)⟩

def target135 : VerifiedReplayKey :=
  ⟨⟨7, 15805, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _ (by decide +kernel)⟩

def target136 : VerifiedReplayKey :=
  ⟨⟨7, 15805, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _ (by decide +kernel)⟩

def target137 : VerifiedReplayKey :=
  ⟨⟨7, 15868, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _ (by decide +kernel)⟩

def target138 : VerifiedReplayKey :=
  ⟨⟨7, 15868, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _ (by decide +kernel)⟩

def target139 : VerifiedReplayKey :=
  ⟨⟨7, 15868, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _ (by decide +kernel)⟩

def target140 : VerifiedReplayKey :=
  ⟨⟨7, 15868, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _ (by decide +kernel)⟩

def target141 : VerifiedReplayKey :=
  ⟨⟨7, 15868, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _ (by decide +kernel)⟩

def target142 : VerifiedReplayKey :=
  ⟨⟨7, 15868, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _ (by decide +kernel)⟩

def target143 : VerifiedReplayKey :=
  ⟨⟨7, 15869, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _ (by decide +kernel)⟩

def target144 : VerifiedReplayKey :=
  ⟨⟨7, 15869, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _ (by decide +kernel)⟩

def target145 : VerifiedReplayKey :=
  ⟨⟨7, 15869, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _ (by decide +kernel)⟩

def target146 : VerifiedReplayKey :=
  ⟨⟨7, 15869, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _ (by decide +kernel)⟩

def target147 : VerifiedReplayKey :=
  ⟨⟨7, 15869, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _ (by decide +kernel)⟩

def target148 : VerifiedReplayKey :=
  ⟨⟨7, 15869, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _ (by decide +kernel)⟩

def target149 : VerifiedReplayKey :=
  ⟨⟨7, 16316, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _ (by decide +kernel)⟩

def target150 : VerifiedReplayKey :=
  ⟨⟨7, 16316, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _ (by decide +kernel)⟩

def target151 : VerifiedReplayKey :=
  ⟨⟨7, 16316, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _ (by decide +kernel)⟩

def target152 : VerifiedReplayKey :=
  ⟨⟨7, 16317, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _ (by decide +kernel)⟩

def target153 : VerifiedReplayKey :=
  ⟨⟨7, 16317, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _ (by decide +kernel)⟩

def target154 : VerifiedReplayKey :=
  ⟨⟨7, 16317, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _ (by decide +kernel)⟩

def target155 : VerifiedReplayKey :=
  ⟨⟨7, 16318, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _ (by decide +kernel)⟩

def target156 : VerifiedReplayKey :=
  ⟨⟨7, 16318, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _ (by decide +kernel)⟩

def target157 : VerifiedReplayKey :=
  ⟨⟨7, 16318, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _ (by decide +kernel)⟩

def target158 : VerifiedReplayKey :=
  ⟨⟨7, 16319, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _ (by decide +kernel)⟩

def target159 : VerifiedReplayKey :=
  ⟨⟨7, 16319, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _ (by decide +kernel)⟩

def target160 : VerifiedReplayKey :=
  ⟨⟨7, 16319, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _ (by decide +kernel)⟩

def pattern0 : Pattern :=
  replayPatternAt 4 ⟨254, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (188486555213851571174687228287119827) 1539597148193990998540987950618902528, #[(⟨6, 254, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 3898, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3902, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3964, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7870, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7932, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7934, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15804, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15805, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15868, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15804, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16316, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × ReplayPermutation) := [(target5, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (target66, ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩), (target69, ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩), (target72, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (target75, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (target93, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (target99, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (target105, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (target111, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (target97, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (target103, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (target109, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (target115, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (target125, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (target131, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (target137, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (target143, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (target97, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (target103, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (target109, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (target115, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (target125, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (target131, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (target137, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (target143, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (target130, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (target135, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (target142, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (target147, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (target149, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (target152, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (target155, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (target158, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowDirectOK pattern0 sizeOK0 5 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 3 ⟨126, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-642835) 67108864, #[(⟨5, 126, 1, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 126, 1, 5, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 254, 1, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 510, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × ReplayPermutation) := [(target3, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (target11, ⟨#[1, 0, 3, 2, 4, 5], #[1, 0, 3, 2, 4, 5]⟩), (target15, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (target22, ⟨#[1, 0, 2, 4, 5, 3], #[1, 0, 2, 5, 3, 4]⟩), (target25, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (target20, ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩), (target26, ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩), (target32, ⟨#[1, 0, 4, 3, 5, 2], #[1, 0, 5, 3, 2, 4]⟩), (target37, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (target24, ⟨#[1, 0, 5, 4, 2, 3], #[1, 0, 4, 5, 3, 2]⟩), (target27, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (target36, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (target38, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (target34, ⟨#[1, 0, 5, 3, 4, 2], #[1, 0, 5, 3, 4, 2]⟩), (target39, ⟨#[1, 0, 5, 3, 4, 2], #[1, 0, 5, 3, 4, 2]⟩), (target42, ⟨#[2, 0, 4, 3, 5, 1], #[1, 5, 0, 3, 2, 4]⟩), (target43, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨126, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-2220413) 67108864, #[(⟨5, 126, 1, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 126, 1, 5, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 254, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 510, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × ReplayPermutation) := [(target4, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (target10, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (target15, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (target19, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (target25, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (target21, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (target26, ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩), (target31, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (target37, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (target23, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (target27, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (target33, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (target38, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (target35, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (target39, ⟨#[1, 0, 5, 3, 4, 2], #[1, 0, 5, 3, 4, 2]⟩), (target41, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (target43, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨126, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-5609987) 67108864, #[(⟨5, 126, 1, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 126, 1, 5, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 954, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4060, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 4061, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × ReplayPermutation) := [(target1, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (target17, ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩), (target21, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (target20, ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩), (target26, ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩), (target28, ⟨#[3, 4, 0, 1, 2, 5], #[2, 3, 4, 0, 1, 5]⟩), (target31, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (target32, ⟨#[1, 0, 4, 3, 5, 2], #[1, 0, 5, 3, 2, 4]⟩), (target37, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (target30, ⟨#[1, 0, 5, 3, 4, 2], #[1, 0, 5, 3, 4, 2]⟩), (target35, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (target34, ⟨#[1, 0, 5, 3, 4, 2], #[1, 0, 5, 3, 4, 2]⟩), (target39, ⟨#[1, 0, 5, 3, 4, 2], #[1, 0, 5, 3, 4, 2]⟩), (target40, ⟨#[3, 4, 0, 1, 2, 5], #[2, 3, 4, 0, 1, 5]⟩), (target41, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (target42, ⟨#[2, 0, 4, 3, 5, 1], #[1, 5, 0, 3, 2, 4]⟩), (target43, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowDirectOK pattern3 sizeOK3 3 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 3 ⟨126, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (395025) 16777216, #[(⟨5, 126, 1, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 126, 1, 5, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 954, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4060, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 4061, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × ReplayPermutation) := [(target2, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (target16, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (target19, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (target22, ⟨#[1, 0, 2, 4, 5, 3], #[1, 0, 2, 5, 3, 4]⟩), (target25, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (target28, ⟨#[3, 4, 0, 1, 2, 5], #[2, 3, 4, 0, 1, 5]⟩), (target31, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (target32, ⟨#[1, 0, 4, 3, 5, 2], #[1, 0, 5, 3, 2, 4]⟩), (target37, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (target29, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (target33, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (target36, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (target38, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (target40, ⟨#[3, 4, 0, 1, 2, 5], #[2, 3, 4, 0, 1, 5]⟩), (target41, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (target42, ⟨#[2, 0, 4, 3, 5, 1], #[1, 5, 0, 3, 2, 4]⟩), (target43, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨126, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-928373) 16777216, #[(⟨5, 126, 1, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 126, 1, 5, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 954, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4060, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 4061, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × ReplayPermutation) := [(target0, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (target18, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (target23, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (target24, ⟨#[1, 0, 5, 4, 2, 3], #[1, 0, 4, 5, 3, 2]⟩), (target27, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (target29, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (target33, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (target36, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (target38, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (target30, ⟨#[1, 0, 5, 3, 4, 2], #[1, 0, 5, 3, 4, 2]⟩), (target35, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (target34, ⟨#[1, 0, 5, 3, 4, 2], #[1, 0, 5, 3, 4, 2]⟩), (target39, ⟨#[1, 0, 5, 3, 4, 2], #[1, 0, 5, 3, 4, 2]⟩), (target40, ⟨#[3, 4, 0, 1, 2, 5], #[2, 3, 4, 0, 1, 5]⟩), (target41, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (target42, ⟨#[2, 0, 4, 3, 5, 1], #[1, 5, 0, 3, 2, 4]⟩), (target43, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 4 ⟨254, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (345662830398054163275087509229) 2535301200456458802993406410752, #[(⟨6, 254, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 1, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 510, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1022, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3902, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × ReplayPermutation) := [(target11, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (target44, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩), (target48, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩), (target54, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (target62, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (target55, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (target63, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (target81, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (target89, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (target56, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (target64, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (target82, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (target90, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (target83, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (target91, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (target119, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (target123, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (target70, ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩), (target76, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (target100, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (target112, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (target102, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (target114, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (target132, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (target144, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (target104, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (target116, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (target133, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (target145, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (target134, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (target146, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (target153, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (target159, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowDirectOK pattern6 sizeOK6 0 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  replayPatternAt 4 ⟨254, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (-3754873241410908963894132723917) 20282409603651670423947251286016, #[(⟨6, 254, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 1006, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1022, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15356, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3964, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × ReplayPermutation) := [(target10, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (target46, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩), (target48, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩), (target58, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (target62, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (target59, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (target63, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (target85, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (target89, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (target60, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (target64, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (target86, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (target90, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (target87, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (target91, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (target121, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (target123, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (target73, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (target76, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (target106, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (target112, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (target108, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (target114, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (target138, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (target144, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (target110, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (target116, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (target139, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (target145, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (target141, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (target146, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (target156, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (target159, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨254, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (4573496363417749724989958577) 277298568799925181577403826176, #[(⟨6, 254, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 1, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2938, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15292, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15356, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16316, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × ReplayPermutation) := [(target9, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (target50, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (target54, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (target58, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (target62, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (target77, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (target81, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (target85, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (target89, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (target78, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (target82, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (target86, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (target90, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (target117, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (target119, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (target121, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (target123, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (target94, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (target100, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (target106, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (target112, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (target126, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (target132, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (target138, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (target144, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (target127, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (target133, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (target139, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (target145, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (target150, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (target153, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (target156, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (target159, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨254, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (10373263) 67108864, #[(⟨6, 254, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2938, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15292, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15356, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16316, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × ReplayPermutation) := [(target8, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (target51, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (target55, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (target59, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (target63, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (target77, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (target81, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (target85, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (target89, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (target79, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (target83, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (target87, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (target91, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (target117, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (target119, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (target121, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (target123, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (target96, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (target102, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (target108, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (target114, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (target126, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (target132, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (target138, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (target144, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (target129, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (target134, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (target141, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (target146, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (target150, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (target153, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (target156, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (target159, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowDirectOK pattern9 sizeOK9 3 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 4 ⟨254, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (1457613) 67108864, #[(⟨6, 254, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 1, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2938, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15292, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15356, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16316, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × ReplayPermutation) := [(target7, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (target52, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (target56, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (target60, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (target64, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (target78, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (target82, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (target86, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (target90, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (target79, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (target83, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (target87, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (target91, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (target117, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (target119, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (target121, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (target123, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (target98, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (target104, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (target110, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (target116, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (target127, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (target133, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (target139, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (target145, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (target129, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (target134, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (target141, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (target146, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (target150, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (target153, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (target156, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (target159, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowDirectOK pattern10 sizeOK10 4 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 4 ⟨254, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (7053075) 67108864, #[(⟨6, 254, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 3898, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3902, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3964, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16316, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × ReplayPermutation) := [(target6, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (target67, ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩), (target70, ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩), (target73, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (target76, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (target94, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (target100, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (target106, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (target112, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (target96, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (target102, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (target108, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (target114, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (target126, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (target132, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (target138, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (target144, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (target98, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (target104, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (target110, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (target116, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (target127, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (target133, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (target139, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (target145, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (target129, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (target134, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (target141, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (target146, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (target150, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (target153, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (target156, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (target159, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowDirectOK pattern11 sizeOK11 5 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 4 ⟨254, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (354969098155935490093929159086615537) 8096088876670429979786176401336434688, #[(⟨6, 254, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 510, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1022, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 3070, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 7102, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 7166, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 15293, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3902, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 7934, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 15805, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 15869, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16317, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × ReplayPermutation) := [(target14, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (target45, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩), (target49, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩), (target57, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (target65, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (target57, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (target65, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (target84, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (target92, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (target57, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (target65, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (target84, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (target92, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (target84, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (target92, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (target120, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (target124, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (target68, ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩), (target74, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (target101, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (target113, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (target101, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (target113, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (target136, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (target148, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (target101, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (target113, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (target136, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (target148, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (target136, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (target148, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (target154, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (target160, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨254, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-1441547393899263389073440179465439729) 12144133315005644969679264602004652032, #[(⟨6, 254, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 1006, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1022, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 3070, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 7164, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 7166, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 15356, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3964, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 7934, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 15868, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 15869, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16318, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × ReplayPermutation) := [(target13, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (target47, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩), (target49, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩), (target61, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (target65, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (target61, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (target65, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (target88, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (target92, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (target61, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (target65, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (target88, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (target92, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (target88, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (target92, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (target122, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (target124, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (target71, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (target74, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (target107, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (target113, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (target107, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (target113, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (target140, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (target148, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (target107, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (target113, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (target140, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (target148, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (target140, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (target148, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (target157, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (target160, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨254, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (-353240793669900454136728640965507879) 12144133315005644969679264602004652032, #[(⟨6, 254, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2938, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7102, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7164, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7166, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15292, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15356, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15805, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15868, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16316, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × ReplayPermutation) := [(target12, ⟨#[0, 1, 4, 3, 2, 5], #[0, 1, 4, 3, 2, 5]⟩), (target53, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (target57, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (target61, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (target65, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (target80, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (target84, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (target88, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (target92, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (target80, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (target84, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (target88, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (target92, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (target118, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (target120, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (target122, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (target124, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (target95, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (target101, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (target107, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (target113, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (target128, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (target136, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (target140, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (target148, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (target128, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (target136, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (target140, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (target148, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (target151, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (target154, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (target157, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (target160, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowDirectOK pattern14 sizeOK14 2 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK14)

def row15 : WeightedRow := ⟨mkRat (-976009) 33554432, #[(⟨6, 254, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2938, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7102, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7164, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7166, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15292, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15356, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15805, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15868, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16316, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  rowOK14 H w D hD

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

end EN.Certificate.ReplayDegreeRows.Rows03088
