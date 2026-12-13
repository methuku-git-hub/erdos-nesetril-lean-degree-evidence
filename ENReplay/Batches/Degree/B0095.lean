module
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayIndexedTargets
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows06080

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys0 : List PatternKey := [⟨5, 223, 0, 1, #[1, 0, 0, 0, 1]⟩, ⟨5, 223, 0, 1, #[1, 0, 1, 0, 0]⟩, ⟨5, 223, 0, 2, #[1, 0, 0, 0, 1]⟩, ⟨5, 223, 0, 2, #[1, 0, 0, 1, 0]⟩, ⟨5, 223, 0, 2, #[1, 0, 1, 0, 0]⟩, ⟨5, 223, 0, 2, #[1, 1, 0, 0, 0]⟩, ⟨5, 223, 0, 2, #[2, 0, 0, 0, 0]⟩]

theorem keysOK0 : canonicalTargetsOK (223 : ActiveMask 3) keys0 = true := by
  decide +kernel

def targetPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys0, canonicalTargetsOK_sound (223 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK0⟩

def keys1 : List PatternKey := [⟨6, 703, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 703, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 703, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 703, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 703, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 703, 0, 2, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK1 : canonicalTargetsOK (703 : ActiveMask 4) keys1 = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, canonicalTargetsOK_sound (703 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK1⟩

def keys2 : List PatternKey := [⟨6, 763, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 763, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 763, 5, 7, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK2 : canonicalTargetsOK (763 : ActiveMask 4) keys2 = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, canonicalTargetsOK_sound (763 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK2⟩

def keys3 : List PatternKey := [⟨6, 959, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 959, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 959, 1, 3, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK3 : canonicalTargetsOK (959 : ActiveMask 4) keys3 = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, canonicalTargetsOK_sound (959 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK3⟩

def keys4 : List PatternKey := [⟨6, 1781, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 1781, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 1781, 6, 7, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK4 : canonicalTargetsOK (1781 : ActiveMask 4) keys4 = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, canonicalTargetsOK_sound (1781 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK4⟩

def keys5 : List PatternKey := [⟨6, 1887, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 1887, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 1887, 2, 3, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK5 : canonicalTargetsOK (1887 : ActiveMask 4) keys5 = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, canonicalTargetsOK_sound (1887 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK5⟩

def keys6 : List PatternKey := [⟨6, 1915, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 1915, 0, 3, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK6 : canonicalTargetsOK (1915 : ActiveMask 4) keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, canonicalTargetsOK_sound (1915 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK6⟩

def keys7 : List PatternKey := [⟨6, 1917, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 1917, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 1917, 6, 8, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK7 : canonicalTargetsOK (1917 : ActiveMask 4) keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, canonicalTargetsOK_sound (1917 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK7⟩

def keys8 : List PatternKey := [⟨6, 1919, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 1919, 0, 3, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK8 : canonicalTargetsOK (1919 : ActiveMask 4) keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, canonicalTargetsOK_sound (1919 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK8⟩

def keys9 : List PatternKey := [⟨6, 2015, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 2015, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 2015, 2, 4, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK9 : canonicalTargetsOK (2015 : ActiveMask 4) keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, canonicalTargetsOK_sound (2015 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK9⟩

def keys10 : List PatternKey := [⟨6, 5943, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5943, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5943, 1, 4, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK10 : canonicalTargetsOK (5943 : ActiveMask 4) keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, canonicalTargetsOK_sound (5943 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK10⟩

def keys11 : List PatternKey := [⟨6, 5951, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5951, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5951, 1, 4, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK11 : canonicalTargetsOK (5951 : ActiveMask 4) keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, canonicalTargetsOK_sound (5951 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK11⟩

def keys12 : List PatternKey := [⟨6, 6010, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6010, 9, 10, #[0, 0, 1, 0, 0, 0]⟩]

theorem keysOK12 : canonicalTargetsOK (6010 : ActiveMask 4) keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, canonicalTargetsOK_sound (6010 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK12⟩

def keys13 : List PatternKey := [⟨6, 6011, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6011, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6011, 1, 4, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK13 : canonicalTargetsOK (6011 : ActiveMask 4) keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, canonicalTargetsOK_sound (6011 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK13⟩

def keys14 : List PatternKey := [⟨6, 6015, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6015, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6015, 1, 4, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK14 : canonicalTargetsOK (6015 : ActiveMask 4) keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, canonicalTargetsOK_sound (6015 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK14⟩

def keys15 : List PatternKey := [⟨6, 7071, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7071, 0, 3, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK15 : canonicalTargetsOK (7071 : ActiveMask 4) keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, canonicalTargetsOK_sound (7071 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK15⟩

def keys16 : List PatternKey := [⟨6, 7101, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7101, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7101, 3, 4, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK16 : canonicalTargetsOK (7101 : ActiveMask 4) keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, canonicalTargetsOK_sound (7101 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK16⟩

def keys17 : List PatternKey := [⟨6, 7103, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7103, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7103, 2, 4, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK17 : canonicalTargetsOK (7103 : ActiveMask 4) keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, canonicalTargetsOK_sound (7103 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK17⟩

def keys18 : List PatternKey := [⟨6, 7166, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7166, 1, 3, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK18 : canonicalTargetsOK (7166 : ActiveMask 4) keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, canonicalTargetsOK_sound (7166 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK18⟩

def keys19 : List PatternKey := [⟨6, 7167, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7167, 1, 3, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK19 : canonicalTargetsOK (7167 : ActiveMask 4) keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, canonicalTargetsOK_sound (7167 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK19⟩

def keys20 : List PatternKey := [⟨7, 2431, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2431, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : indexedTargetsOK_seven (2431 : ActiveMask 5) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, indexedTargetsOK_seven_sound (2431 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK20⟩

def keys21 : List PatternKey := [⟨7, 2927, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2927, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : indexedTargetsOK_seven (2927 : ActiveMask 5) keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, indexedTargetsOK_seven_sound (2927 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK21⟩

def keys22 : List PatternKey := [⟨7, 2943, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2943, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2943, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : indexedTargetsOK_seven (2943 : ActiveMask 5) keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, indexedTargetsOK_seven_sound (2943 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK22⟩

def keys23 : List PatternKey := [⟨7, 6831, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : indexedTargetsOK_seven (6831 : ActiveMask 5) keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, indexedTargetsOK_seven_sound (6831 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK23⟩

def keys24 : List PatternKey := [⟨7, 6847, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6847, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6847, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK24 : indexedTargetsOK_seven (6847 : ActiveMask 5) keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, indexedTargetsOK_seven_sound (6847 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK24⟩

def keys25 : List PatternKey := [⟨7, 6907, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6907, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK25 : indexedTargetsOK_seven (6907 : ActiveMask 5) keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, indexedTargetsOK_seven_sound (6907 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK25⟩

def keys26 : List PatternKey := [⟨7, 6911, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6911, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK26 : indexedTargetsOK_seven (6911 : ActiveMask 5) keys26 = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, indexedTargetsOK_seven_sound (6911 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK26⟩

def keys27 : List PatternKey := [⟨7, 7095, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7095, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK27 : indexedTargetsOK_seven (7095 : ActiveMask 5) keys27 = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, indexedTargetsOK_seven_sound (7095 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK27⟩

def keys28 : List PatternKey := [⟨7, 7103, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7103, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7103, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK28 : indexedTargetsOK_seven (7103 : ActiveMask 5) keys28 = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, indexedTargetsOK_seven_sound (7103 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK28⟩

def keys29 : List PatternKey := [⟨7, 39543, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39543, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK29 : indexedTargetsOK_seven (39543 : ActiveMask 5) keys29 = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, indexedTargetsOK_seven_sound (39543 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK29⟩

def keys30 : List PatternKey := [⟨7, 39551, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39551, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39551, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK30 : indexedTargetsOK_seven (39551 : ActiveMask 5) keys30 = true := by
  decide +kernel

def targetPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys30, indexedTargetsOK_seven_sound (39551 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK30⟩

def keys31 : List PatternKey := [⟨7, 39675, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39675, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39675, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK31 : indexedTargetsOK_seven (39675 : ActiveMask 5) keys31 = true := by
  decide +kernel

def targetPart31 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys31, indexedTargetsOK_seven_sound (39675 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK31⟩

def keys32 : List PatternKey := [⟨7, 39679, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39679, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39679, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK32 : indexedTargetsOK_seven (39679 : ActiveMask 5) keys32 = true := by
  decide +kernel

def targetPart32 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys32, indexedTargetsOK_seven_sound (39679 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK32⟩

def keys33 : List PatternKey := [⟨7, 42103, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK33 : indexedTargetsOK_seven (42103 : ActiveMask 5) keys33 = true := by
  decide +kernel

def targetPart33 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys33, indexedTargetsOK_seven_sound (42103 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK33⟩

def keys34 : List PatternKey := [⟨7, 42111, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42111, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK34 : indexedTargetsOK_seven (42111 : ActiveMask 5) keys34 = true := by
  decide +kernel

def targetPart34 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys34, indexedTargetsOK_seven_sound (42111 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK34⟩

def keys35 : List PatternKey := [⟨7, 42235, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42235, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK35 : indexedTargetsOK_seven (42235 : ActiveMask 5) keys35 = true := by
  decide +kernel

def targetPart35 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys35, indexedTargetsOK_seven_sound (42235 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK35⟩

def keys36 : List PatternKey := [⟨7, 42239, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42239, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42239, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK36 : indexedTargetsOK_seven (42239 : ActiveMask 5) keys36 = true := by
  decide +kernel

def targetPart36 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys36, indexedTargetsOK_seven_sound (42239 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK36⟩

def keys37 : List PatternKey := [⟨7, 43823, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK37 : indexedTargetsOK_seven (43823 : ActiveMask 5) keys37 = true := by
  decide +kernel

def targetPart37 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys37, indexedTargetsOK_seven_sound (43823 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK37⟩

def keys38 : List PatternKey := [⟨7, 43839, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43839, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK38 : indexedTargetsOK_seven (43839 : ActiveMask 5) keys38 = true := by
  decide +kernel

def targetPart38 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys38, indexedTargetsOK_seven_sound (43839 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK38⟩

def keys39 : List PatternKey := [⟨7, 43901, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43901, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK39 : indexedTargetsOK_seven (43901 : ActiveMask 5) keys39 = true := by
  decide +kernel

def targetPart39 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys39, indexedTargetsOK_seven_sound (43901 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK39⟩

def keys40 : List PatternKey := [⟨7, 43903, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43903, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43903, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK40 : indexedTargetsOK_seven (43903 : ActiveMask 5) keys40 = true := by
  decide +kernel

def targetPart40 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys40, indexedTargetsOK_seven_sound (43903 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK40⟩

def keys41 : List PatternKey := [⟨7, 44030, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44030, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK41 : indexedTargetsOK_seven (44030 : ActiveMask 5) keys41 = true := by
  decide +kernel

def targetPart41 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys41, indexedTargetsOK_seven_sound (44030 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK41⟩

def keys42 : List PatternKey := [⟨7, 44031, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44031, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK42 : indexedTargetsOK_seven (44031 : ActiveMask 5) keys42 = true := by
  decide +kernel

def targetPart42 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys42, indexedTargetsOK_seven_sound (44031 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK42⟩

def keys43 : List PatternKey := [⟨7, 44283, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44283, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK43 : indexedTargetsOK_seven (44283 : ActiveMask 5) keys43 = true := by
  decide +kernel

def targetPart43 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys43, indexedTargetsOK_seven_sound (44283 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK43⟩

def keys44 : List PatternKey := [⟨7, 44287, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44287, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK44 : indexedTargetsOK_seven (44287 : ActiveMask 5) keys44 = true := by
  decide +kernel

def targetPart44 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys44, indexedTargetsOK_seven_sound (44287 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK44⟩

def keys45 : List PatternKey := [⟨7, 44349, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK45 : indexedTargetsOK_seven (44349 : ActiveMask 5) keys45 = true := by
  decide +kernel

def targetPart45 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys45, indexedTargetsOK_seven_sound (44349 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK45⟩

def keys46 : List PatternKey := [⟨7, 44351, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44351, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44351, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK46 : indexedTargetsOK_seven (44351 : ActiveMask 5) keys46 = true := by
  decide +kernel

def targetPart46 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys46, indexedTargetsOK_seven_sound (44351 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK46⟩

def keys47 : List PatternKey := [⟨7, 44413, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44413, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK47 : indexedTargetsOK_seven (44413 : ActiveMask 5) keys47 = true := by
  decide +kernel

def targetPart47 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys47, indexedTargetsOK_seven_sound (44413 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK47⟩

def keys48 : List PatternKey := [⟨7, 44415, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44415, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44415, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK48 : indexedTargetsOK_seven (44415 : ActiveMask 5) keys48 = true := by
  decide +kernel

def targetPart48 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys48, indexedTargetsOK_seven_sound (44415 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK48⟩

def keys49 : List PatternKey := [⟨7, 44478, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44478, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK49 : indexedTargetsOK_seven (44478 : ActiveMask 5) keys49 = true := by
  decide +kernel

def targetPart49 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys49, indexedTargetsOK_seven_sound (44478 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK49⟩

def keys50 : List PatternKey := [⟨7, 44479, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44479, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44479, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK50 : indexedTargetsOK_seven (44479 : ActiveMask 5) keys50 = true := by
  decide +kernel

def targetPart50 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys50, indexedTargetsOK_seven_sound (44479 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK50⟩

def keys51 : List PatternKey := [⟨7, 44542, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44542, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44542, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK51 : indexedTargetsOK_seven (44542 : ActiveMask 5) keys51 = true := by
  decide +kernel

def targetPart51 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys51, indexedTargetsOK_seven_sound (44542 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK51⟩

def keys52 : List PatternKey := [⟨7, 44543, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44543, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44543, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK52 : indexedTargetsOK_seven (44543 : ActiveMask 5) keys52 = true := by
  decide +kernel

def targetPart52 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys52, indexedTargetsOK_seven_sound (44543 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK52⟩

def keys53 : List PatternKey := [⟨7, 44862, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK53 : indexedTargetsOK_seven (44862 : ActiveMask 5) keys53 = true := by
  decide +kernel

def targetPart53 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys53, indexedTargetsOK_seven_sound (44862 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK53⟩

def keys54 : List PatternKey := [⟨7, 44863, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44863, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK54 : indexedTargetsOK_seven (44863 : ActiveMask 5) keys54 = true := by
  decide +kernel

def targetPart54 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys54, indexedTargetsOK_seven_sound (44863 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK54⟩

def keys55 : List PatternKey := [⟨7, 44926, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44926, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK55 : indexedTargetsOK_seven (44926 : ActiveMask 5) keys55 = true := by
  decide +kernel

def targetPart55 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys55, indexedTargetsOK_seven_sound (44926 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK55⟩

def keys56 : List PatternKey := [⟨7, 44927, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44927, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44927, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK56 : indexedTargetsOK_seven (44927 : ActiveMask 5) keys56 = true := by
  decide +kernel

def targetPart56 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys56, indexedTargetsOK_seven_sound (44927 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK56⟩

def keys57 : List PatternKey := [⟨7, 45054, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 45054, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK57 : indexedTargetsOK_seven (45054 : ActiveMask 5) keys57 = true := by
  decide +kernel

def targetPart57 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys57, indexedTargetsOK_seven_sound (45054 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK57⟩

def keys58 : List PatternKey := [⟨7, 45055, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 45055, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK58 : indexedTargetsOK_seven (45055 : ActiveMask 5) keys58 = true := by
  decide +kernel

def targetPart58 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys58, indexedTargetsOK_seven_sound (45055 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK58⟩

def targetParts : List {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  [targetPart0, targetPart1, targetPart2, targetPart3, targetPart4, targetPart5, targetPart6, targetPart7, targetPart8, targetPart9, targetPart10, targetPart11, targetPart12, targetPart13, targetPart14, targetPart15, targetPart16, targetPart17, targetPart18, targetPart19, targetPart20, targetPart21, targetPart22, targetPart23, targetPart24, targetPart25, targetPart26, targetPart27, targetPart28, targetPart29, targetPart30, targetPart31, targetPart32, targetPart33, targetPart34, targetPart35, targetPart36, targetPart37, targetPart38, targetPart39, targetPart40, targetPart41, targetPart42, targetPart43, targetPart44, targetPart45, targetPart46, targetPart47, targetPart48, targetPart49, targetPart50, targetPart51, targetPart52, targetPart53, targetPart54, targetPart55, targetPart56, targetPart57, targetPart58]

def targets : Array PatternKey := (targetParts.flatMap Subtype.val).toArray

theorem targetsValid : ∀ k ∈ targets.toList, ∃ K, serialize K = k := by
  intro k hk
  simp only [targets, List.toList_toArray, List.mem_flatMap] at hk
  obtain ⟨part, _, hk⟩ := hk
  exact part.property k hk

def pattern0 : Pattern :=
  replayPatternAt 3 ⟨223, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-1167345) 67108864, #[(⟨5, 223, 0, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1917, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (Nat × ReplayPermutation) := [(1, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (13, ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩), (16, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (25, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (30, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (28, ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩), (33, ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩), (43, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (46, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (35, ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩), (38, ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩), (43, ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩), (46, ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩), (52, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (55, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (57, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (59, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowWitnessOK targets pattern0 sizeOK0 1 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 3 ⟨223, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-472391) 67108864, #[(⟨5, 223, 0, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7166, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (Nat × ReplayPermutation) := [(0, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (20, ⟨#[1, 2, 3, 0, 4, 5], #[3, 0, 1, 2, 4, 5]⟩), (23, ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩), (28, ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩), (33, ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩), (35, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (38, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (43, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (46, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (42, ⟨#[2, 3, 4, 0, 1, 5], #[3, 4, 0, 1, 2, 5]⟩), (50, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (52, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (55, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (52, ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩), (55, ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩), (57, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (59, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowWitnessOK targets pattern1 sizeOK1 3 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 3 ⟨223, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-472391) 67108864, #[(⟨5, 223, 0, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7166, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (Nat × ReplayPermutation) := [(0, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (20, ⟨#[1, 2, 3, 0, 4, 5], #[3, 0, 1, 2, 4, 5]⟩), (23, ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩), (28, ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩), (33, ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩), (35, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (38, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (43, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (46, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (42, ⟨#[2, 3, 4, 0, 1, 5], #[3, 4, 0, 1, 2, 5]⟩), (50, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (52, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (55, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (52, ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩), (55, ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩), (57, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (59, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowWitnessOK targets pattern2 sizeOK2 3 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 4 ⟨703, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-635743) 67108864, #[(⟨6, 703, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6911, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7103, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43839, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44031, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44287, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44415, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44479, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44543, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44863, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 45055, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (Nat × ReplayPermutation) := [(10, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (61, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩), (65, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩), (65, ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩), (74, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (70, ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩), (79, ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩), (83, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (89, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (70, ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩), (83, ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩), (79, ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩), (89, ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩), (102, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (106, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (106, ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩), (110, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (93, ⟨#[0, 1, 2, 5, 6, 3, 4], #[0, 1, 2, 5, 6, 3, 4]⟩), (97, ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩), (97, ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩), (114, ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩), (118, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (123, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (127, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (133, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (118, ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩), (127, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (123, ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩), (133, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (137, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (141, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (141, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (146, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowWitnessOK targets pattern3 sizeOK3 0 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 4 ⟨703, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (314777) 16777216, #[(⟨6, 703, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2927, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39543, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44543, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44478, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (Nat × ReplayPermutation) := [(9, ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩), (63, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩), (65, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩), (72, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (74, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (77, ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩), (79, ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩), (86, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (89, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (81, ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩), (83, ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩), (86, ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩), (89, ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩), (104, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (106, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (108, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (110, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (95, ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩), (97, ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩), (112, ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩), (114, ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩), (121, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (123, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (130, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (133, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (125, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (127, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (130, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (133, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (139, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (141, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (144, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (146, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowWitnessOK targets pattern4 sizeOK4 1 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 4 ⟨703, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (314777) 16777216, #[(⟨6, 703, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2927, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7095, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44543, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44413, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (Nat × ReplayPermutation) := [(9, ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩), (63, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩), (65, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩), (72, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (74, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (77, ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩), (79, ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩), (86, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (89, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (81, ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩), (83, ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩), (86, ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩), (89, ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩), (104, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (106, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (108, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (110, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (95, ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩), (97, ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩), (112, ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩), (114, ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩), (121, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (123, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (130, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (133, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (125, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (127, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (130, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (133, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (139, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (141, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (144, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (146, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowWitnessOK targets pattern5 sizeOK5 1 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 4 ⟨703, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-25461) 33554432, #[(⟨6, 703, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6831, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43839, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43903, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44030, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44927, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 45054, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (Nat × ReplayPermutation) := [(8, ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩), (68, ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩), (70, ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩), (77, ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩), (79, ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩), (81, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (83, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (86, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (89, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (100, ⟨#[0, 3, 4, 1, 2, 6, 5], #[0, 3, 4, 1, 2, 6, 5]⟩), (102, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (104, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (106, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (104, ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩), (106, ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩), (108, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (110, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (116, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (118, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (121, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (123, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (125, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (127, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (130, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (133, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (136, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (137, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (139, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (141, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (139, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (141, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (144, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (146, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowWitnessOK targets pattern6 sizeOK6 3 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  replayPatternAt 4 ⟨703, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (-25461) 33554432, #[(⟨6, 703, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6831, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43839, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43903, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44030, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44927, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 45054, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (Nat × ReplayPermutation) := [(8, ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩), (68, ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩), (70, ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩), (77, ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩), (79, ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩), (81, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (83, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (86, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (89, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (100, ⟨#[0, 3, 4, 1, 2, 6, 5], #[0, 3, 4, 1, 2, 6, 5]⟩), (102, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (104, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (106, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (104, ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩), (106, ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩), (108, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (110, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (116, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (118, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (121, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (123, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (125, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (127, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (130, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (133, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (136, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (137, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (139, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (141, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (139, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (141, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (144, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (146, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowWitnessOK targets pattern7 sizeOK7 3 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 4 ⟨703, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (56767) 16777216, #[(⟨6, 703, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42103, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42239, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44283, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44351, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44413, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44415, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44478, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44479, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44542, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44543, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44862, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44927, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 45054, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (Nat × ReplayPermutation) := [(7, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (92, ⟨#[0, 1, 2, 5, 6, 3, 4], #[0, 1, 2, 5, 6, 3, 4]⟩), (93, ⟨#[0, 1, 2, 5, 6, 3, 4], #[0, 1, 2, 5, 6, 3, 4]⟩), (95, ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩), (97, ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩), (95, ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩), (97, ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩), (112, ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩), (114, ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩), (116, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (118, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (121, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (123, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (125, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (127, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (130, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (133, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (116, ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩), (118, ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩), (125, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (127, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (121, ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩), (123, ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩), (130, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (133, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (136, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (137, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (139, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (141, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (139, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (141, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (144, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (146, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowWitnessOK targets pattern8 sizeOK8 5 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  replayPatternAt 3 ⟨223, (0, 1), (0, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (-1425247) 67108864, #[(⟨5, 223, 0, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (Nat × ReplayPermutation) := [(6, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (12, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (17, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (18, ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩), (31, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (22, ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩), (32, ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩), (39, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (47, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (24, ⟨#[0, 3, 2, 4, 1, 5], #[0, 4, 2, 1, 3, 5]⟩), (40, ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩), (34, ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩), (48, ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩), (49, ⟨#[0, 2, 5, 1, 3, 4], #[0, 3, 1, 4, 5, 2]⟩), (54, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (56, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (60, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowWitnessOK targets pattern9 sizeOK9 0 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 3 ⟨223, (0, 1), (0, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-1126167) 67108864, #[(⟨5, 223, 0, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 2, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (Nat × ReplayPermutation) := [(5, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (14, ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩), (17, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (26, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (31, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (27, ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩), (32, ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩), (44, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (47, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (37, ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩), (40, ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩), (45, ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩), (48, ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩), (51, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (54, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (58, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (60, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowWitnessOK targets pattern10 sizeOK10 1 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 3 ⟨223, (0, 1), (0, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-969621) 67108864, #[(⟨5, 223, 0, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 2, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (Nat × ReplayPermutation) := [(4, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (15, ⟨#[1, 2, 0, 4, 3, 5], #[2, 0, 1, 4, 3, 5]⟩), (18, ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩), (26, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (31, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (36, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (39, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (44, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (47, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (29, ⟨#[1, 3, 0, 5, 2, 4], #[2, 0, 4, 1, 5, 3]⟩), (34, ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩), (45, ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩), (48, ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩), (53, ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩), (56, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (58, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (60, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowWitnessOK targets pattern11 sizeOK11 2 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 3 ⟨223, (0, 1), (0, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (-292395) 67108864, #[(⟨5, 223, 0, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (Nat × ReplayPermutation) := [(3, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (19, ⟨#[1, 2, 3, 0, 4, 5], #[3, 0, 1, 2, 4, 5]⟩), (22, ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩), (27, ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩), (32, ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩), (36, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (39, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (44, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (47, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (41, ⟨#[2, 3, 4, 0, 1, 5], #[3, 4, 0, 1, 2, 5]⟩), (49, ⟨#[0, 2, 5, 1, 3, 4], #[0, 3, 1, 4, 5, 2]⟩), (51, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (54, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (53, ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩), (56, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (58, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (60, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowWitnessOK targets pattern12 sizeOK12 3 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  replayPatternAt 3 ⟨223, (0, 1), (0, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-542699) 67108864, #[(⟨5, 223, 0, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 2, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (Nat × ReplayPermutation) := [(2, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (21, ⟨#[1, 3, 2, 4, 0, 5], #[4, 0, 2, 1, 3, 5]⟩), (24, ⟨#[0, 3, 2, 4, 1, 5], #[0, 4, 2, 1, 3, 5]⟩), (37, ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩), (40, ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩), (29, ⟨#[1, 3, 0, 5, 2, 4], #[2, 0, 4, 1, 5, 3]⟩), (34, ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩), (45, ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩), (48, ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩), (41, ⟨#[2, 3, 4, 0, 1, 5], #[3, 4, 0, 1, 2, 5]⟩), (49, ⟨#[0, 2, 5, 1, 3, 4], #[0, 3, 1, 4, 5, 2]⟩), (51, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (54, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (53, ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩), (56, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (58, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (60, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowWitnessOK targets pattern13 sizeOK13 4 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 4 ⟨703, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (-648025) 33554432, #[(⟨6, 703, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43839, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (Nat × ReplayPermutation) := [(12, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (62, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩), (66, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩), (67, ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩), (75, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (69, ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩), (78, ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩), (84, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (90, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (71, ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩), (85, ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩), (80, ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩), (91, ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩), (101, ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩), (105, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (107, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (111, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (94, ⟨#[0, 1, 2, 5, 6, 3, 4], #[0, 1, 2, 5, 6, 3, 4]⟩), (98, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (99, ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩), (115, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (117, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (122, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (128, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (134, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (119, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (129, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (124, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (135, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (138, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (142, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (143, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (147, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowWitnessOK targets pattern14 sizeOK14 0 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 4 ⟨703, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-309805) 33554432, #[(⟨6, 703, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (Nat × ReplayPermutation) := [(11, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (64, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩), (66, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩), (73, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (75, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (76, ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩), (78, ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩), (87, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (90, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (82, ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩), (85, ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩), (88, ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩), (91, ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩), (103, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (105, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (109, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (111, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (96, ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩), (98, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (113, ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩), (115, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (120, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (122, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (131, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (134, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (126, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (129, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (132, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (135, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (140, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (142, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (145, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (147, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowWitnessOK targets pattern15 sizeOK15 1 witnesses15 row15 = true := by
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 1 row15
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK15)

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

end EN.Certificate.ReplayDegreeRows.Rows06080
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06096

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys0 : List PatternKey := [⟨5, 223, 0, 3, #[1, 0, 0, 0, 1]⟩, ⟨5, 223, 0, 3, #[1, 0, 0, 1, 0]⟩, ⟨5, 223, 0, 3, #[1, 0, 1, 0, 0]⟩, ⟨5, 223, 0, 3, #[1, 1, 0, 0, 0]⟩, ⟨5, 223, 0, 3, #[2, 0, 0, 0, 0]⟩]

theorem keysOK0 : canonicalTargetsOK (223 : ActiveMask 3) keys0 = true := by
  decide +kernel

def targetPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys0, canonicalTargetsOK_sound (223 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK0⟩

def keys1 : List PatternKey := [⟨6, 703, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 703, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 703, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 703, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 703, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 703, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 703, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 703, 0, 3, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 703, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 703, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 703, 0, 4, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK1 : canonicalTargetsOK (703 : ActiveMask 4) keys1 = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, canonicalTargetsOK_sound (703 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK1⟩

def keys2 : List PatternKey := [⟨6, 763, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 763, 5, 6, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK2 : canonicalTargetsOK (763 : ActiveMask 4) keys2 = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, canonicalTargetsOK_sound (763 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK2⟩

def keys3 : List PatternKey := [⟨6, 959, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 959, 1, 2, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK3 : canonicalTargetsOK (959 : ActiveMask 4) keys3 = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, canonicalTargetsOK_sound (959 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK3⟩

def keys4 : List PatternKey := [⟨6, 1781, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 1781, 5, 7, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK4 : canonicalTargetsOK (1781 : ActiveMask 4) keys4 = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, canonicalTargetsOK_sound (1781 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK4⟩

def keys5 : List PatternKey := [⟨6, 1887, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 1887, 0, 4, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK5 : canonicalTargetsOK (1887 : ActiveMask 4) keys5 = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, canonicalTargetsOK_sound (1887 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK5⟩

def keys6 : List PatternKey := [⟨6, 1915, 0, 4, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK6 : canonicalTargetsOK (1915 : ActiveMask 4) keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, canonicalTargetsOK_sound (1915 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK6⟩

def keys7 : List PatternKey := [⟨6, 1917, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 1917, 5, 6, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK7 : canonicalTargetsOK (1917 : ActiveMask 4) keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, canonicalTargetsOK_sound (1917 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK7⟩

def keys8 : List PatternKey := [⟨6, 1919, 0, 4, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK8 : canonicalTargetsOK (1919 : ActiveMask 4) keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, canonicalTargetsOK_sound (1919 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK8⟩

def keys9 : List PatternKey := [⟨6, 2015, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 2015, 1, 2, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK9 : canonicalTargetsOK (2015 : ActiveMask 4) keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, canonicalTargetsOK_sound (2015 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK9⟩

def keys10 : List PatternKey := [⟨6, 5943, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5943, 1, 2, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK10 : canonicalTargetsOK (5943 : ActiveMask 4) keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, canonicalTargetsOK_sound (5943 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK10⟩

def keys11 : List PatternKey := [⟨6, 5951, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5951, 1, 2, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK11 : canonicalTargetsOK (5951 : ActiveMask 4) keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, canonicalTargetsOK_sound (5951 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK11⟩

def keys12 : List PatternKey := [⟨6, 6010, 1, 10, #[0, 0, 1, 0, 0, 0]⟩]

theorem keysOK12 : canonicalTargetsOK (6010 : ActiveMask 4) keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, canonicalTargetsOK_sound (6010 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK12⟩

def keys13 : List PatternKey := [⟨6, 6011, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6011, 1, 3, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK13 : canonicalTargetsOK (6011 : ActiveMask 4) keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, canonicalTargetsOK_sound (6011 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK13⟩

def keys14 : List PatternKey := [⟨6, 6015, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6015, 1, 3, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK14 : canonicalTargetsOK (6015 : ActiveMask 4) keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, canonicalTargetsOK_sound (6015 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK14⟩

def keys15 : List PatternKey := [⟨6, 7071, 0, 3, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK15 : canonicalTargetsOK (7071 : ActiveMask 4) keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, canonicalTargetsOK_sound (7071 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK15⟩

def keys16 : List PatternKey := [⟨6, 7101, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7101, 2, 3, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK16 : canonicalTargetsOK (7101 : ActiveMask 4) keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, canonicalTargetsOK_sound (7101 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK16⟩

def keys17 : List PatternKey := [⟨6, 7103, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7103, 2, 3, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK17 : canonicalTargetsOK (7103 : ActiveMask 4) keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, canonicalTargetsOK_sound (7103 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK17⟩

def keys18 : List PatternKey := [⟨6, 7166, 1, 4, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK18 : canonicalTargetsOK (7166 : ActiveMask 4) keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, canonicalTargetsOK_sound (7166 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK18⟩

def keys19 : List PatternKey := [⟨6, 7167, 1, 4, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK19 : canonicalTargetsOK (7167 : ActiveMask 4) keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, canonicalTargetsOK_sound (7167 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK19⟩

def keys20 : List PatternKey := [⟨7, 2431, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2431, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : indexedTargetsOK_seven (2431 : ActiveMask 5) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, indexedTargetsOK_seven_sound (2431 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK20⟩

def keys21 : List PatternKey := [⟨7, 2927, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2927, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2927, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : indexedTargetsOK_seven (2927 : ActiveMask 5) keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, indexedTargetsOK_seven_sound (2927 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK21⟩

def keys22 : List PatternKey := [⟨7, 2943, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2943, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2943, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2943, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2943, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : indexedTargetsOK_seven (2943 : ActiveMask 5) keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, indexedTargetsOK_seven_sound (2943 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK22⟩

def keys23 : List PatternKey := [⟨7, 6831, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6831, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6831, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6831, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : indexedTargetsOK_seven (6831 : ActiveMask 5) keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, indexedTargetsOK_seven_sound (6831 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK23⟩

def keys24 : List PatternKey := [⟨7, 6847, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6847, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6847, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6847, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6847, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6847, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK24 : indexedTargetsOK_seven (6847 : ActiveMask 5) keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, indexedTargetsOK_seven_sound (6847 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK24⟩

def keys25 : List PatternKey := [⟨7, 6907, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6907, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK25 : indexedTargetsOK_seven (6907 : ActiveMask 5) keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, indexedTargetsOK_seven_sound (6907 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK25⟩

def keys26 : List PatternKey := [⟨7, 6911, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6911, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6911, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK26 : indexedTargetsOK_seven (6911 : ActiveMask 5) keys26 = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, indexedTargetsOK_seven_sound (6911 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK26⟩

def keys27 : List PatternKey := [⟨7, 7095, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7095, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7095, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7095, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK27 : indexedTargetsOK_seven (7095 : ActiveMask 5) keys27 = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, indexedTargetsOK_seven_sound (7095 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK27⟩

def keys28 : List PatternKey := [⟨7, 7103, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7103, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7103, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7103, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7103, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7103, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK28 : indexedTargetsOK_seven (7103 : ActiveMask 5) keys28 = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, indexedTargetsOK_seven_sound (7103 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK28⟩

def keys29 : List PatternKey := [⟨7, 39543, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39543, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39543, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39543, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK29 : indexedTargetsOK_seven (39543 : ActiveMask 5) keys29 = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, indexedTargetsOK_seven_sound (39543 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK29⟩

def keys30 : List PatternKey := [⟨7, 39551, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39551, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39551, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39551, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39551, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39551, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK30 : indexedTargetsOK_seven (39551 : ActiveMask 5) keys30 = true := by
  decide +kernel

def targetPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys30, indexedTargetsOK_seven_sound (39551 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK30⟩

def keys31 : List PatternKey := [⟨7, 39675, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39675, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39675, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39675, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK31 : indexedTargetsOK_seven (39675 : ActiveMask 5) keys31 = true := by
  decide +kernel

def targetPart31 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys31, indexedTargetsOK_seven_sound (39675 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK31⟩

def keys32 : List PatternKey := [⟨7, 39679, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39679, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39679, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39679, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39679, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39679, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK32 : indexedTargetsOK_seven (39679 : ActiveMask 5) keys32 = true := by
  decide +kernel

def targetPart32 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys32, indexedTargetsOK_seven_sound (39679 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK32⟩

def keys33 : List PatternKey := [⟨7, 42103, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42103, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK33 : indexedTargetsOK_seven (42103 : ActiveMask 5) keys33 = true := by
  decide +kernel

def targetPart33 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys33, indexedTargetsOK_seven_sound (42103 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK33⟩

def keys34 : List PatternKey := [⟨7, 42111, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42111, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42111, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK34 : indexedTargetsOK_seven (42111 : ActiveMask 5) keys34 = true := by
  decide +kernel

def targetPart34 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys34, indexedTargetsOK_seven_sound (42111 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK34⟩

def keys35 : List PatternKey := [⟨7, 42235, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42235, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42235, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42235, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK35 : indexedTargetsOK_seven (42235 : ActiveMask 5) keys35 = true := by
  decide +kernel

def targetPart35 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys35, indexedTargetsOK_seven_sound (42235 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK35⟩

def keys36 : List PatternKey := [⟨7, 42239, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42239, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42239, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42239, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42239, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK36 : indexedTargetsOK_seven (42239 : ActiveMask 5) keys36 = true := by
  decide +kernel

def targetPart36 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys36, indexedTargetsOK_seven_sound (42239 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK36⟩

def keys37 : List PatternKey := [⟨7, 43823, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43823, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK37 : indexedTargetsOK_seven (43823 : ActiveMask 5) keys37 = true := by
  decide +kernel

def targetPart37 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys37, indexedTargetsOK_seven_sound (43823 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK37⟩

def keys38 : List PatternKey := [⟨7, 43839, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43839, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43839, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK38 : indexedTargetsOK_seven (43839 : ActiveMask 5) keys38 = true := by
  decide +kernel

def targetPart38 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys38, indexedTargetsOK_seven_sound (43839 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK38⟩

def keys39 : List PatternKey := [⟨7, 43901, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43901, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43901, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43901, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK39 : indexedTargetsOK_seven (43901 : ActiveMask 5) keys39 = true := by
  decide +kernel

def targetPart39 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys39, indexedTargetsOK_seven_sound (43901 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK39⟩

def keys40 : List PatternKey := [⟨7, 43903, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43903, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43903, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43903, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43903, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43903, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK40 : indexedTargetsOK_seven (43903 : ActiveMask 5) keys40 = true := by
  decide +kernel

def targetPart40 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys40, indexedTargetsOK_seven_sound (43903 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK40⟩

def keys41 : List PatternKey := [⟨7, 44030, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44030, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK41 : indexedTargetsOK_seven (44030 : ActiveMask 5) keys41 = true := by
  decide +kernel

def targetPart41 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys41, indexedTargetsOK_seven_sound (44030 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK41⟩

def keys42 : List PatternKey := [⟨7, 44031, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44031, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44031, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK42 : indexedTargetsOK_seven (44031 : ActiveMask 5) keys42 = true := by
  decide +kernel

def targetPart42 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys42, indexedTargetsOK_seven_sound (44031 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK42⟩

def keys43 : List PatternKey := [⟨7, 44283, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44283, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK43 : indexedTargetsOK_seven (44283 : ActiveMask 5) keys43 = true := by
  decide +kernel

def targetPart43 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys43, indexedTargetsOK_seven_sound (44283 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK43⟩

def keys44 : List PatternKey := [⟨7, 44287, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44287, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK44 : indexedTargetsOK_seven (44287 : ActiveMask 5) keys44 = true := by
  decide +kernel

def targetPart44 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys44, indexedTargetsOK_seven_sound (44287 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK44⟩

def keys45 : List PatternKey := [⟨7, 44349, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44349, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44349, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44349, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK45 : indexedTargetsOK_seven (44349 : ActiveMask 5) keys45 = true := by
  decide +kernel

def targetPart45 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys45, indexedTargetsOK_seven_sound (44349 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK45⟩

def keys46 : List PatternKey := [⟨7, 44351, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44351, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44351, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44351, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44351, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44351, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK46 : indexedTargetsOK_seven (44351 : ActiveMask 5) keys46 = true := by
  decide +kernel

def targetPart46 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys46, indexedTargetsOK_seven_sound (44351 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK46⟩

def keys47 : List PatternKey := [⟨7, 44413, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44413, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44413, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44413, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK47 : indexedTargetsOK_seven (44413 : ActiveMask 5) keys47 = true := by
  decide +kernel

def targetPart47 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys47, indexedTargetsOK_seven_sound (44413 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK47⟩

def keys48 : List PatternKey := [⟨7, 44415, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44415, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44415, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44415, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44415, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44415, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK48 : indexedTargetsOK_seven (44415 : ActiveMask 5) keys48 = true := by
  decide +kernel

def targetPart48 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys48, indexedTargetsOK_seven_sound (44415 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK48⟩

def keys49 : List PatternKey := [⟨7, 44478, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44478, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44478, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44478, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK49 : indexedTargetsOK_seven (44478 : ActiveMask 5) keys49 = true := by
  decide +kernel

def targetPart49 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys49, indexedTargetsOK_seven_sound (44478 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK49⟩

def keys50 : List PatternKey := [⟨7, 44479, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44479, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44479, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44479, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44479, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44479, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK50 : indexedTargetsOK_seven (44479 : ActiveMask 5) keys50 = true := by
  decide +kernel

def targetPart50 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys50, indexedTargetsOK_seven_sound (44479 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK50⟩

def keys51 : List PatternKey := [⟨7, 44542, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44542, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44542, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44542, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK51 : indexedTargetsOK_seven (44542 : ActiveMask 5) keys51 = true := by
  decide +kernel

def targetPart51 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys51, indexedTargetsOK_seven_sound (44542 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK51⟩

def keys52 : List PatternKey := [⟨7, 44543, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44543, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44543, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44543, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44543, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44543, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK52 : indexedTargetsOK_seven (44543 : ActiveMask 5) keys52 = true := by
  decide +kernel

def targetPart52 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys52, indexedTargetsOK_seven_sound (44543 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK52⟩

def keys53 : List PatternKey := [⟨7, 44862, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44862, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK53 : indexedTargetsOK_seven (44862 : ActiveMask 5) keys53 = true := by
  decide +kernel

def targetPart53 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys53, indexedTargetsOK_seven_sound (44862 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK53⟩

def keys54 : List PatternKey := [⟨7, 44863, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44863, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44863, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK54 : indexedTargetsOK_seven (44863 : ActiveMask 5) keys54 = true := by
  decide +kernel

def targetPart54 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys54, indexedTargetsOK_seven_sound (44863 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK54⟩

def keys55 : List PatternKey := [⟨7, 44926, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44926, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44926, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44926, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK55 : indexedTargetsOK_seven (44926 : ActiveMask 5) keys55 = true := by
  decide +kernel

def targetPart55 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys55, indexedTargetsOK_seven_sound (44926 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK55⟩

def keys56 : List PatternKey := [⟨7, 44927, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44927, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44927, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44927, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44927, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44927, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK56 : indexedTargetsOK_seven (44927 : ActiveMask 5) keys56 = true := by
  decide +kernel

def targetPart56 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys56, indexedTargetsOK_seven_sound (44927 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK56⟩

def keys57 : List PatternKey := [⟨7, 45054, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 45054, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK57 : indexedTargetsOK_seven (45054 : ActiveMask 5) keys57 = true := by
  decide +kernel

def targetPart57 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys57, indexedTargetsOK_seven_sound (45054 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK57⟩

def keys58 : List PatternKey := [⟨7, 45055, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 45055, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 45055, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK58 : indexedTargetsOK_seven (45055 : ActiveMask 5) keys58 = true := by
  decide +kernel

def targetPart58 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys58, indexedTargetsOK_seven_sound (45055 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK58⟩

def targetParts : List {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  [targetPart0, targetPart1, targetPart2, targetPart3, targetPart4, targetPart5, targetPart6, targetPart7, targetPart8, targetPart9, targetPart10, targetPart11, targetPart12, targetPart13, targetPart14, targetPart15, targetPart16, targetPart17, targetPart18, targetPart19, targetPart20, targetPart21, targetPart22, targetPart23, targetPart24, targetPart25, targetPart26, targetPart27, targetPart28, targetPart29, targetPart30, targetPart31, targetPart32, targetPart33, targetPart34, targetPart35, targetPart36, targetPart37, targetPart38, targetPart39, targetPart40, targetPart41, targetPart42, targetPart43, targetPart44, targetPart45, targetPart46, targetPart47, targetPart48, targetPart49, targetPart50, targetPart51, targetPart52, targetPart53, targetPart54, targetPart55, targetPart56, targetPart57, targetPart58]

def targets : Array PatternKey := (targetParts.flatMap Subtype.val).toArray

theorem targetsValid : ∀ k ∈ targets.toList, ∃ K, serialize K = k := by
  intro k hk
  simp only [targets, List.toList_toArray, List.mem_flatMap] at hk
  obtain ⟨part, _, hk⟩ := hk
  exact part.property k hk

def pattern0 : Pattern :=
  replayPatternAt 4 ⟨703, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (265757) 16777216, #[(⟨6, 703, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2927, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (Nat × ReplayPermutation) := [(8, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (50, ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩), (54, ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩), (66, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (68, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (81, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (85, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (91, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (95, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (74, ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩), (79, ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩), (94, ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩), (99, ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩), (123, ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩), (128, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (130, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (132, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (109, ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩), (114, ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩), (135, ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩), (137, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (159, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (163, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (169, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (173, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (152, ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩), (157, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (172, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (177, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (187, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (192, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (194, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (196, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowWitnessOK targets pattern0 sizeOK0 2 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 4 ⟨703, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-147445) 8388608, #[(⟨6, 703, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6831, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43839, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (Nat × ReplayPermutation) := [(7, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (56, ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩), (60, ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩), (71, ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩), (75, ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩), (81, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (85, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (91, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (95, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (115, ⟨#[0, 3, 4, 1, 2, 6, 5], #[0, 3, 4, 1, 2, 6, 5]⟩), (117, ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩), (120, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (124, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (123, ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩), (128, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (130, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (132, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (139, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (143, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (149, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (153, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (159, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (163, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (169, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (173, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (179, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (181, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (184, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (188, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (187, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (192, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (194, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (196, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowWitnessOK targets pattern1 sizeOK1 3 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 4 ⟨703, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-548121) 67108864, #[(⟨6, 703, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6831, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43839, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (Nat × ReplayPermutation) := [(6, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (59, ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩), (64, ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩), (84, ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩), (89, ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩), (74, ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩), (79, ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩), (94, ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩), (99, ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩), (115, ⟨#[0, 3, 4, 1, 2, 6, 5], #[0, 3, 4, 1, 2, 6, 5]⟩), (117, ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩), (120, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (124, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (123, ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩), (128, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (130, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (132, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (142, ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩), (147, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (162, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (167, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (152, ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩), (157, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (172, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (177, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (179, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (181, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (184, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (188, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (187, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (192, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (194, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (196, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowWitnessOK targets pattern2 sizeOK2 4 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 4 ⟨703, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (76979) 33554432, #[(⟨6, 703, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42103, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (Nat × ReplayPermutation) := [(5, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (101, ⟨#[0, 1, 2, 5, 6, 3, 4], #[0, 1, 2, 5, 6, 3, 4]⟩), (104, ⟨#[0, 1, 2, 5, 6, 3, 4], #[0, 1, 2, 5, 6, 3, 4]⟩), (106, ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩), (110, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (109, ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩), (114, ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩), (135, ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩), (137, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (139, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (143, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (149, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (153, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (159, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (163, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (169, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (173, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (142, ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩), (147, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (162, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (167, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (152, ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩), (157, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (172, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (177, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (179, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (181, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (184, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (188, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (187, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (192, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (194, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (196, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowWitnessOK targets pattern3 sizeOK3 5 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 3 ⟨223, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-1006261) 67108864, #[(⟨5, 223, 0, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (Nat × ReplayPermutation) := [(4, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (14, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (18, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (19, ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩), (27, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (23, ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩), (28, ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩), (32, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (37, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (22, ⟨#[0, 3, 2, 4, 1, 5], #[0, 4, 2, 1, 3, 5]⟩), (33, ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩), (29, ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩), (38, ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩), (39, ⟨#[0, 4, 3, 2, 1, 5], #[0, 4, 3, 2, 1, 5]⟩), (42, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (43, ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩), (45, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowWitnessOK targets pattern4 sizeOK4 0 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 3 ⟨223, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (60053) 67108864, #[(⟨5, 223, 0, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (Nat × ReplayPermutation) := [(3, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (16, ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩), (18, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (24, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (27, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (25, ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩), (28, ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩), (35, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (37, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (31, ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩), (33, ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩), (36, ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩), (38, ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩), (40, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (42, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (44, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (45, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowWitnessOK targets pattern5 sizeOK5 1 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 3 ⟨223, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-590525) 67108864, #[(⟨5, 223, 0, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (Nat × ReplayPermutation) := [(2, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (17, ⟨#[1, 2, 0, 4, 3, 5], #[2, 0, 1, 4, 3, 5]⟩), (19, ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩), (24, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (27, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (30, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (32, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (35, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (37, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (26, ⟨#[1, 3, 0, 5, 2, 4], #[2, 0, 4, 1, 5, 3]⟩), (29, ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩), (36, ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩), (38, ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩), (41, ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩), (43, ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩), (44, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (45, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowWitnessOK targets pattern6 sizeOK6 2 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  replayPatternAt 3 ⟨223, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (-281439) 33554432, #[(⟨5, 223, 0, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (Nat × ReplayPermutation) := [(1, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (21, ⟨#[1, 2, 3, 0, 4, 5], #[3, 0, 1, 2, 4, 5]⟩), (23, ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩), (25, ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩), (28, ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩), (30, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (32, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (35, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (37, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (34, ⟨#[2, 4, 3, 1, 0, 5], #[4, 3, 0, 2, 1, 5]⟩), (39, ⟨#[0, 4, 3, 2, 1, 5], #[0, 4, 3, 2, 1, 5]⟩), (40, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (42, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (41, ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩), (43, ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩), (44, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (45, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowWitnessOK targets pattern7 sizeOK7 3 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 3 ⟨223, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (-132013) 67108864, #[(⟨5, 223, 0, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (Nat × ReplayPermutation) := [(0, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (20, ⟨#[1, 3, 2, 4, 0, 5], #[4, 0, 2, 1, 3, 5]⟩), (22, ⟨#[0, 3, 2, 4, 1, 5], #[0, 4, 2, 1, 3, 5]⟩), (31, ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩), (33, ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩), (26, ⟨#[1, 3, 0, 5, 2, 4], #[2, 0, 4, 1, 5, 3]⟩), (29, ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩), (36, ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩), (38, ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩), (34, ⟨#[2, 4, 3, 1, 0, 5], #[4, 3, 0, 2, 1, 5]⟩), (39, ⟨#[0, 4, 3, 2, 1, 5], #[0, 4, 3, 2, 1, 5]⟩), (40, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (42, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (41, ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩), (43, ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩), (44, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (45, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowWitnessOK targets pattern8 sizeOK8 4 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  replayPatternAt 4 ⟨703, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (-821763) 67108864, #[(⟨6, 703, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43839, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (Nat × ReplayPermutation) := [(14, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (46, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩), (51, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩), (53, ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩), (69, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (62, ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩), (76, ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩), (86, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (96, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (61, ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩), (88, ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩), (78, ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩), (98, ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩), (118, ⟨#[0, 4, 3, 2, 1, 6, 5], #[0, 4, 3, 2, 1, 6, 5]⟩), (125, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (127, ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩), (133, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (105, ⟨#[0, 1, 2, 5, 6, 3, 4], #[0, 1, 2, 5, 6, 3, 4]⟩), (111, ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩), (113, ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩), (138, ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩), (145, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (155, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (164, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (174, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (146, ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩), (166, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (156, ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩), (176, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (182, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (189, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (191, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (197, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowWitnessOK targets pattern9 sizeOK9 0 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 4 ⟨703, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (431965) 67108864, #[(⟨6, 703, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (Nat × ReplayPermutation) := [(13, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (48, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩), (51, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩), (67, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (69, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (72, ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩), (76, ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩), (92, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (96, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (83, ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩), (88, ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩), (93, ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩), (98, ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩), (121, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (125, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (131, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (133, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (107, ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩), (111, ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩), (136, ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩), (138, ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩), (150, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (155, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (170, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (174, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (161, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (166, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (171, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (176, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (185, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (189, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (195, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (197, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowWitnessOK targets pattern10 sizeOK10 1 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 4 ⟨703, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-190777) 33554432, #[(⟨6, 703, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 0, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2927, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (Nat × ReplayPermutation) := [(12, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (49, ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩), (53, ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩), (67, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (69, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (82, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (86, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (92, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (96, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (73, ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩), (78, ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩), (93, ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩), (98, ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩), (122, ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩), (127, ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩), (131, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (133, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (108, ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩), (113, ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩), (136, ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩), (138, ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩), (160, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (164, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (170, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (174, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (151, ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩), (156, ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩), (171, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (176, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (186, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (191, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (195, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (197, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowWitnessOK targets pattern11 sizeOK11 2 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 4 ⟨703, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (224185) 67108864, #[(⟨6, 703, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6831, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43839, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (Nat × ReplayPermutation) := [(11, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (58, ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩), (62, ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩), (72, ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩), (76, ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩), (82, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (86, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (92, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (96, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (116, ⟨#[0, 4, 3, 2, 1, 6, 5], #[0, 4, 3, 2, 1, 6, 5]⟩), (118, ⟨#[0, 4, 3, 2, 1, 6, 5], #[0, 4, 3, 2, 1, 6, 5]⟩), (121, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (125, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (122, ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩), (127, ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩), (131, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (133, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (140, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (145, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (150, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (155, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (160, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (164, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (170, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (174, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (180, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (182, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (185, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (189, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (186, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (191, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (195, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (197, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowWitnessOK targets pattern12 sizeOK12 3 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  replayPatternAt 4 ⟨703, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (98963) 16777216, #[(⟨6, 703, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6831, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43839, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (Nat × ReplayPermutation) := [(10, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (57, ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩), (61, ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩), (83, ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩), (88, ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩), (73, ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩), (78, ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩), (93, ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩), (98, ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩), (116, ⟨#[0, 4, 3, 2, 1, 6, 5], #[0, 4, 3, 2, 1, 6, 5]⟩), (118, ⟨#[0, 4, 3, 2, 1, 6, 5], #[0, 4, 3, 2, 1, 6, 5]⟩), (121, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (125, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (122, ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩), (127, ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩), (131, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (133, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (141, ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩), (146, ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩), (161, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (166, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (151, ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩), (156, ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩), (171, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (176, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (180, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (182, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (185, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (189, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (186, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (191, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (195, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (197, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowWitnessOK targets pattern13 sizeOK13 4 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 4 ⟨703, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (1130547) 67108864, #[(⟨6, 703, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42103, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (Nat × ReplayPermutation) := [(9, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (102, ⟨#[0, 1, 2, 5, 6, 3, 4], #[0, 1, 2, 5, 6, 3, 4]⟩), (105, ⟨#[0, 1, 2, 5, 6, 3, 4], #[0, 1, 2, 5, 6, 3, 4]⟩), (107, ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩), (111, ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩), (108, ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩), (113, ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩), (136, ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩), (138, ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩), (140, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (145, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (150, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (155, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (160, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (164, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (170, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (174, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (141, ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩), (146, ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩), (161, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (166, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (151, ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩), (156, ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩), (171, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (176, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (180, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (182, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (185, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (189, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (186, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (191, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (195, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (197, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowWitnessOK targets pattern14 sizeOK14 5 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 4 ⟨703, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-709355) 67108864, #[(⟨6, 703, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43839, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (Nat × ReplayPermutation) := [(15, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (47, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩), (52, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩), (55, ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩), (70, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (63, ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩), (77, ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩), (87, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (97, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (65, ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩), (90, ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩), (80, ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩), (100, ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩), (119, ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩), (126, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (129, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (134, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (103, ⟨#[0, 1, 2, 5, 6, 3, 4], #[0, 1, 2, 5, 6, 3, 4]⟩), (110, ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩), (112, ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩), (137, ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩), (144, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (154, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (165, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (175, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (148, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (168, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (158, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (178, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (183, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (190, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (193, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (198, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowWitnessOK targets pattern15 sizeOK15 0 witnesses15 row15 = true := by
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 0 row15
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK15)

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

end EN.Certificate.ReplayDegreeRows.Rows06096
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06112

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys0 : List PatternKey := [⟨5, 223, 0, 4, #[1, 0, 0, 0, 1]⟩, ⟨5, 223, 0, 4, #[1, 0, 0, 1, 0]⟩, ⟨5, 223, 0, 4, #[1, 0, 1, 0, 0]⟩, ⟨5, 223, 0, 4, #[1, 1, 0, 0, 0]⟩, ⟨5, 223, 0, 4, #[2, 0, 0, 0, 0]⟩]

theorem keysOK0 : canonicalTargetsOK (223 : ActiveMask 3) keys0 = true := by
  decide +kernel

def targetPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys0, canonicalTargetsOK_sound (223 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK0⟩

def keys1 : List PatternKey := [⟨6, 703, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 703, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 703, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 703, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 703, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 703, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 703, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 703, 0, 5, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 703, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 703, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 703, 0, 5, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK1 : canonicalTargetsOK (703 : ActiveMask 4) keys1 = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, canonicalTargetsOK_sound (703 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK1⟩

def keys2 : List PatternKey := [⟨6, 763, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 763, 1, 5, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK2 : canonicalTargetsOK (763 : ActiveMask 4) keys2 = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, canonicalTargetsOK_sound (763 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK2⟩

def keys3 : List PatternKey := [⟨6, 959, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 959, 1, 5, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK3 : canonicalTargetsOK (959 : ActiveMask 4) keys3 = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, canonicalTargetsOK_sound (959 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK3⟩

def keys4 : List PatternKey := [⟨6, 1781, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 1781, 6, 9, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK4 : canonicalTargetsOK (1781 : ActiveMask 4) keys4 = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, canonicalTargetsOK_sound (1781 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK4⟩

def keys5 : List PatternKey := [⟨6, 1887, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 1887, 2, 6, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK5 : canonicalTargetsOK (1887 : ActiveMask 4) keys5 = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, canonicalTargetsOK_sound (1887 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK5⟩

def keys6 : List PatternKey := [⟨6, 1915, 0, 1, #[0, 0, 1, 0, 0, 0]⟩]

theorem keysOK6 : canonicalTargetsOK (1915 : ActiveMask 4) keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, canonicalTargetsOK_sound (1915 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK6⟩

def keys7 : List PatternKey := [⟨6, 1917, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 1917, 2, 6, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK7 : canonicalTargetsOK (1917 : ActiveMask 4) keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, canonicalTargetsOK_sound (1917 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK7⟩

def keys8 : List PatternKey := [⟨6, 1919, 0, 5, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK8 : canonicalTargetsOK (1919 : ActiveMask 4) keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, canonicalTargetsOK_sound (1919 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK8⟩

def keys9 : List PatternKey := [⟨6, 2015, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 2015, 2, 6, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK9 : canonicalTargetsOK (2015 : ActiveMask 4) keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, canonicalTargetsOK_sound (2015 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK9⟩

def keys10 : List PatternKey := [⟨6, 5943, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5943, 1, 2, #[0, 0, 1, 0, 0, 0]⟩]

theorem keysOK10 : canonicalTargetsOK (5943 : ActiveMask 4) keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, canonicalTargetsOK_sound (5943 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK10⟩

def keys11 : List PatternKey := [⟨6, 5951, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5951, 1, 5, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK11 : canonicalTargetsOK (5951 : ActiveMask 4) keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, canonicalTargetsOK_sound (5951 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK11⟩

def keys12 : List PatternKey := [⟨6, 6010, 9, 12, #[0, 0, 1, 0, 0, 0]⟩]

theorem keysOK12 : canonicalTargetsOK (6010 : ActiveMask 4) keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, canonicalTargetsOK_sound (6010 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK12⟩

def keys13 : List PatternKey := [⟨6, 6011, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6011, 1, 5, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK13 : canonicalTargetsOK (6011 : ActiveMask 4) keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, canonicalTargetsOK_sound (6011 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK13⟩

def keys14 : List PatternKey := [⟨6, 6015, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6015, 1, 5, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK14 : canonicalTargetsOK (6015 : ActiveMask 4) keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, canonicalTargetsOK_sound (6015 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK14⟩

def keys15 : List PatternKey := [⟨6, 7071, 0, 7, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK15 : canonicalTargetsOK (7071 : ActiveMask 4) keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, canonicalTargetsOK_sound (7071 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK15⟩

def keys16 : List PatternKey := [⟨6, 7101, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7101, 3, 7, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK16 : canonicalTargetsOK (7101 : ActiveMask 4) keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, canonicalTargetsOK_sound (7101 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK16⟩

def keys17 : List PatternKey := [⟨6, 7103, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7103, 2, 9, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK17 : canonicalTargetsOK (7103 : ActiveMask 4) keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, canonicalTargetsOK_sound (7103 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK17⟩

def keys18 : List PatternKey := [⟨6, 7166, 1, 9, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK18 : canonicalTargetsOK (7166 : ActiveMask 4) keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, canonicalTargetsOK_sound (7166 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK18⟩

def keys19 : List PatternKey := [⟨6, 7167, 1, 9, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK19 : canonicalTargetsOK (7167 : ActiveMask 4) keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, canonicalTargetsOK_sound (7167 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK19⟩

def keys20 : List PatternKey := [⟨7, 2431, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : indexedTargetsOK_seven (2431 : ActiveMask 5) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, indexedTargetsOK_seven_sound (2431 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK20⟩

def keys21 : List PatternKey := [⟨7, 2927, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2927, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2927, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2927, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : indexedTargetsOK_seven (2927 : ActiveMask 5) keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, indexedTargetsOK_seven_sound (2927 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK21⟩

def keys22 : List PatternKey := [⟨7, 2943, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2943, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2943, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2943, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : indexedTargetsOK_seven (2943 : ActiveMask 5) keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, indexedTargetsOK_seven_sound (2943 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK22⟩

def keys23 : List PatternKey := [⟨7, 6831, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6831, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6831, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6831, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : indexedTargetsOK_seven (6831 : ActiveMask 5) keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, indexedTargetsOK_seven_sound (6831 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK23⟩

def keys24 : List PatternKey := [⟨7, 6847, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6847, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6847, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6847, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK24 : indexedTargetsOK_seven (6847 : ActiveMask 5) keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, indexedTargetsOK_seven_sound (6847 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK24⟩

def keys25 : List PatternKey := [⟨7, 6907, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6907, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK25 : indexedTargetsOK_seven (6907 : ActiveMask 5) keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, indexedTargetsOK_seven_sound (6907 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK25⟩

def keys26 : List PatternKey := [⟨7, 6911, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6911, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK26 : indexedTargetsOK_seven (6911 : ActiveMask 5) keys26 = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, indexedTargetsOK_seven_sound (6911 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK26⟩

def keys27 : List PatternKey := [⟨7, 7095, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7095, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7095, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7095, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK27 : indexedTargetsOK_seven (7095 : ActiveMask 5) keys27 = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, indexedTargetsOK_seven_sound (7095 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK27⟩

def keys28 : List PatternKey := [⟨7, 7103, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7103, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7103, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7103, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK28 : indexedTargetsOK_seven (7103 : ActiveMask 5) keys28 = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, indexedTargetsOK_seven_sound (7103 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK28⟩

def keys29 : List PatternKey := [⟨7, 39543, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39543, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39543, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39543, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK29 : indexedTargetsOK_seven (39543 : ActiveMask 5) keys29 = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, indexedTargetsOK_seven_sound (39543 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK29⟩

def keys30 : List PatternKey := [⟨7, 39551, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39551, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39551, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39551, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK30 : indexedTargetsOK_seven (39551 : ActiveMask 5) keys30 = true := by
  decide +kernel

def targetPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys30, indexedTargetsOK_seven_sound (39551 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK30⟩

def keys31 : List PatternKey := [⟨7, 39675, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39675, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39675, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39675, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK31 : indexedTargetsOK_seven (39675 : ActiveMask 5) keys31 = true := by
  decide +kernel

def targetPart31 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys31, indexedTargetsOK_seven_sound (39675 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK31⟩

def keys32 : List PatternKey := [⟨7, 39679, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39679, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39679, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39679, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK32 : indexedTargetsOK_seven (39679 : ActiveMask 5) keys32 = true := by
  decide +kernel

def targetPart32 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys32, indexedTargetsOK_seven_sound (39679 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK32⟩

def keys33 : List PatternKey := [⟨7, 42103, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42103, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK33 : indexedTargetsOK_seven (42103 : ActiveMask 5) keys33 = true := by
  decide +kernel

def targetPart33 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys33, indexedTargetsOK_seven_sound (42103 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK33⟩

def keys34 : List PatternKey := [⟨7, 42111, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42111, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK34 : indexedTargetsOK_seven (42111 : ActiveMask 5) keys34 = true := by
  decide +kernel

def targetPart34 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys34, indexedTargetsOK_seven_sound (42111 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK34⟩

def keys35 : List PatternKey := [⟨7, 42235, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42235, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42235, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42235, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK35 : indexedTargetsOK_seven (42235 : ActiveMask 5) keys35 = true := by
  decide +kernel

def targetPart35 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys35, indexedTargetsOK_seven_sound (42235 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK35⟩

def keys36 : List PatternKey := [⟨7, 42239, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42239, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42239, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42239, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK36 : indexedTargetsOK_seven (42239 : ActiveMask 5) keys36 = true := by
  decide +kernel

def targetPart36 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys36, indexedTargetsOK_seven_sound (42239 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK36⟩

def keys37 : List PatternKey := [⟨7, 43823, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43823, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK37 : indexedTargetsOK_seven (43823 : ActiveMask 5) keys37 = true := by
  decide +kernel

def targetPart37 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys37, indexedTargetsOK_seven_sound (43823 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK37⟩

def keys38 : List PatternKey := [⟨7, 43839, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43839, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK38 : indexedTargetsOK_seven (43839 : ActiveMask 5) keys38 = true := by
  decide +kernel

def targetPart38 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys38, indexedTargetsOK_seven_sound (43839 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK38⟩

def keys39 : List PatternKey := [⟨7, 43901, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43901, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43901, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43901, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK39 : indexedTargetsOK_seven (43901 : ActiveMask 5) keys39 = true := by
  decide +kernel

def targetPart39 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys39, indexedTargetsOK_seven_sound (43901 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK39⟩

def keys40 : List PatternKey := [⟨7, 43903, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43903, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43903, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43903, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK40 : indexedTargetsOK_seven (43903 : ActiveMask 5) keys40 = true := by
  decide +kernel

def targetPart40 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys40, indexedTargetsOK_seven_sound (43903 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK40⟩

def keys41 : List PatternKey := [⟨7, 44030, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44030, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK41 : indexedTargetsOK_seven (44030 : ActiveMask 5) keys41 = true := by
  decide +kernel

def targetPart41 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys41, indexedTargetsOK_seven_sound (44030 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK41⟩

def keys42 : List PatternKey := [⟨7, 44031, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44031, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK42 : indexedTargetsOK_seven (44031 : ActiveMask 5) keys42 = true := by
  decide +kernel

def targetPart42 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys42, indexedTargetsOK_seven_sound (44031 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK42⟩

def keys43 : List PatternKey := [⟨7, 44283, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44283, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK43 : indexedTargetsOK_seven (44283 : ActiveMask 5) keys43 = true := by
  decide +kernel

def targetPart43 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys43, indexedTargetsOK_seven_sound (44283 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK43⟩

def keys44 : List PatternKey := [⟨7, 44287, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44287, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK44 : indexedTargetsOK_seven (44287 : ActiveMask 5) keys44 = true := by
  decide +kernel

def targetPart44 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys44, indexedTargetsOK_seven_sound (44287 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK44⟩

def keys45 : List PatternKey := [⟨7, 44349, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44349, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44349, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44349, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK45 : indexedTargetsOK_seven (44349 : ActiveMask 5) keys45 = true := by
  decide +kernel

def targetPart45 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys45, indexedTargetsOK_seven_sound (44349 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK45⟩

def keys46 : List PatternKey := [⟨7, 44351, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44351, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44351, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44351, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK46 : indexedTargetsOK_seven (44351 : ActiveMask 5) keys46 = true := by
  decide +kernel

def targetPart46 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys46, indexedTargetsOK_seven_sound (44351 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK46⟩

def keys47 : List PatternKey := [⟨7, 44413, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44413, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44413, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44413, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK47 : indexedTargetsOK_seven (44413 : ActiveMask 5) keys47 = true := by
  decide +kernel

def targetPart47 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys47, indexedTargetsOK_seven_sound (44413 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK47⟩

def keys48 : List PatternKey := [⟨7, 44415, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44415, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44415, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44415, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK48 : indexedTargetsOK_seven (44415 : ActiveMask 5) keys48 = true := by
  decide +kernel

def targetPart48 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys48, indexedTargetsOK_seven_sound (44415 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK48⟩

def keys49 : List PatternKey := [⟨7, 44478, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44478, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44478, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44478, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK49 : indexedTargetsOK_seven (44478 : ActiveMask 5) keys49 = true := by
  decide +kernel

def targetPart49 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys49, indexedTargetsOK_seven_sound (44478 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK49⟩

def keys50 : List PatternKey := [⟨7, 44479, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44479, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44479, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44479, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK50 : indexedTargetsOK_seven (44479 : ActiveMask 5) keys50 = true := by
  decide +kernel

def targetPart50 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys50, indexedTargetsOK_seven_sound (44479 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK50⟩

def keys51 : List PatternKey := [⟨7, 44542, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44542, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44542, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44542, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK51 : indexedTargetsOK_seven (44542 : ActiveMask 5) keys51 = true := by
  decide +kernel

def targetPart51 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys51, indexedTargetsOK_seven_sound (44542 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK51⟩

def keys52 : List PatternKey := [⟨7, 44543, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44543, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44543, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44543, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK52 : indexedTargetsOK_seven (44543 : ActiveMask 5) keys52 = true := by
  decide +kernel

def targetPart52 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys52, indexedTargetsOK_seven_sound (44543 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK52⟩

def keys53 : List PatternKey := [⟨7, 44862, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44862, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK53 : indexedTargetsOK_seven (44862 : ActiveMask 5) keys53 = true := by
  decide +kernel

def targetPart53 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys53, indexedTargetsOK_seven_sound (44862 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK53⟩

def keys54 : List PatternKey := [⟨7, 44863, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44863, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK54 : indexedTargetsOK_seven (44863 : ActiveMask 5) keys54 = true := by
  decide +kernel

def targetPart54 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys54, indexedTargetsOK_seven_sound (44863 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK54⟩

def keys55 : List PatternKey := [⟨7, 44926, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44926, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44926, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44926, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK55 : indexedTargetsOK_seven (44926 : ActiveMask 5) keys55 = true := by
  decide +kernel

def targetPart55 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys55, indexedTargetsOK_seven_sound (44926 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK55⟩

def keys56 : List PatternKey := [⟨7, 44927, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44927, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44927, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44927, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK56 : indexedTargetsOK_seven (44927 : ActiveMask 5) keys56 = true := by
  decide +kernel

def targetPart56 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys56, indexedTargetsOK_seven_sound (44927 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK56⟩

def keys57 : List PatternKey := [⟨7, 45054, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 45054, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK57 : indexedTargetsOK_seven (45054 : ActiveMask 5) keys57 = true := by
  decide +kernel

def targetPart57 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys57, indexedTargetsOK_seven_sound (45054 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK57⟩

def keys58 : List PatternKey := [⟨7, 45055, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 45055, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK58 : indexedTargetsOK_seven (45055 : ActiveMask 5) keys58 = true := by
  decide +kernel

def targetPart58 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys58, indexedTargetsOK_seven_sound (45055 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK58⟩

def targetParts : List {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  [targetPart0, targetPart1, targetPart2, targetPart3, targetPart4, targetPart5, targetPart6, targetPart7, targetPart8, targetPart9, targetPart10, targetPart11, targetPart12, targetPart13, targetPart14, targetPart15, targetPart16, targetPart17, targetPart18, targetPart19, targetPart20, targetPart21, targetPart22, targetPart23, targetPart24, targetPart25, targetPart26, targetPart27, targetPart28, targetPart29, targetPart30, targetPart31, targetPart32, targetPart33, targetPart34, targetPart35, targetPart36, targetPart37, targetPart38, targetPart39, targetPart40, targetPart41, targetPart42, targetPart43, targetPart44, targetPart45, targetPart46, targetPart47, targetPart48, targetPart49, targetPart50, targetPart51, targetPart52, targetPart53, targetPart54, targetPart55, targetPart56, targetPart57, targetPart58]

def targets : Array PatternKey := (targetParts.flatMap Subtype.val).toArray

theorem targetsValid : ∀ k ∈ targets.toList, ∃ K, serialize K = k := by
  intro k hk
  simp only [targets, List.toList_toArray, List.mem_flatMap] at hk
  obtain ⟨part, _, hk⟩ := hk
  exact part.property k hk

def pattern0 : Pattern :=
  replayPatternAt 4 ⟨703, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (8215) 4194304, #[(⟨6, 703, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (Nat × ReplayPermutation) := [(9, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (47, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩), (51, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩), (63, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (65, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (67, ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩), (71, ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩), (83, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (87, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (77, ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩), (81, ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩), (85, ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩), (89, ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩), (107, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (111, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (115, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (117, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (95, ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩), (99, ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩), (119, ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩), (121, ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩), (131, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (135, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (147, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (151, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (141, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (145, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (149, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (153, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (159, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (163, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (167, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (169, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowWitnessOK targets pattern0 sizeOK0 1 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 4 ⟨703, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (183227) 67108864, #[(⟨6, 703, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2927, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (Nat × ReplayPermutation) := [(8, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (49, ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩), (53, ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩), (63, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (65, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (75, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (79, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (83, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (87, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (69, ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩), (73, ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩), (85, ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩), (89, ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩), (109, ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩), (113, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (115, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (117, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (97, ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩), (101, ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩), (119, ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩), (121, ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩), (139, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (143, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (147, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (151, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (133, ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩), (137, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (149, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (153, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (161, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (165, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (167, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (169, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowWitnessOK targets pattern1 sizeOK1 2 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 4 ⟨703, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-376795) 67108864, #[(⟨6, 703, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6831, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43839, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (Nat × ReplayPermutation) := [(7, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (55, ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩), (59, ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩), (67, ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩), (71, ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩), (75, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (79, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (83, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (87, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (103, ⟨#[0, 3, 4, 1, 2, 6, 5], #[0, 3, 4, 1, 2, 6, 5]⟩), (105, ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩), (107, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (111, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (109, ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩), (113, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (115, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (117, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (123, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (127, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (131, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (135, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (139, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (143, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (147, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (151, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (155, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (157, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (159, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (163, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (161, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (165, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (167, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (169, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowWitnessOK targets pattern2 sizeOK2 3 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 4 ⟨703, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-424977) 67108864, #[(⟨6, 703, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6831, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43839, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (Nat × ReplayPermutation) := [(6, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (57, ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩), (61, ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩), (77, ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩), (81, ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩), (69, ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩), (73, ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩), (85, ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩), (89, ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩), (103, ⟨#[0, 3, 4, 1, 2, 6, 5], #[0, 3, 4, 1, 2, 6, 5]⟩), (105, ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩), (107, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (111, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (109, ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩), (113, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (115, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (117, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (125, ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩), (129, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (141, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (145, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (133, ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩), (137, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (149, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (153, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (155, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (157, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (159, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (163, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (161, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (165, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (167, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (169, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowWitnessOK targets pattern3 sizeOK3 4 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 4 ⟨703, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (118589) 67108864, #[(⟨6, 703, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42103, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (Nat × ReplayPermutation) := [(5, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (91, ⟨#[0, 1, 2, 5, 6, 3, 4], #[0, 1, 2, 5, 6, 3, 4]⟩), (93, ⟨#[0, 1, 2, 5, 6, 3, 4], #[0, 1, 2, 5, 6, 3, 4]⟩), (95, ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩), (99, ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩), (97, ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩), (101, ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩), (119, ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩), (121, ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩), (123, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (127, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (131, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (135, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (139, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (143, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (147, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (151, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (125, ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩), (129, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (141, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (145, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (133, ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩), (137, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (149, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (153, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (155, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (157, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (159, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (163, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (161, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (165, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (167, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (169, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowWitnessOK targets pattern4 sizeOK4 5 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 3 ⟨223, (0, 1), (1, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-438319) 67108864, #[(⟨5, 223, 0, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (Nat × ReplayPermutation) := [(4, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (15, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (18, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (19, ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩), (27, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (22, ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩), (28, ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩), (32, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (37, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (23, ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩), (33, ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩), (29, ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩), (38, ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩), (39, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (42, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (43, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (45, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowWitnessOK targets pattern5 sizeOK5 0 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 3 ⟨223, (0, 1), (1, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (522993) 67108864, #[(⟨5, 223, 0, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (Nat × ReplayPermutation) := [(3, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (16, ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩), (18, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (24, ⟨#[2, 0, 1, 3, 4, 5], #[1, 2, 0, 3, 4, 5]⟩), (27, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (25, ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩), (28, ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩), (35, ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩), (37, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (31, ⟨#[2, 0, 3, 4, 1, 5], #[1, 4, 0, 2, 3, 5]⟩), (33, ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩), (36, ⟨#[1, 2, 0, 5, 3, 4], #[2, 0, 1, 4, 5, 3]⟩), (38, ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩), (40, ⟨#[1, 0, 5, 2, 4, 3], #[1, 0, 3, 5, 4, 2]⟩), (42, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (44, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (45, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowWitnessOK targets pattern6 sizeOK6 1 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  replayPatternAt 3 ⟨223, (0, 1), (1, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (39293) 67108864, #[(⟨5, 223, 0, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (Nat × ReplayPermutation) := [(2, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (17, ⟨#[1, 2, 0, 4, 3, 5], #[2, 0, 1, 4, 3, 5]⟩), (19, ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩), (24, ⟨#[2, 0, 1, 3, 4, 5], #[1, 2, 0, 3, 4, 5]⟩), (27, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (30, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (32, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (35, ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩), (37, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (26, ⟨#[1, 3, 0, 5, 2, 4], #[2, 0, 4, 1, 5, 3]⟩), (29, ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩), (36, ⟨#[1, 2, 0, 5, 3, 4], #[2, 0, 1, 4, 5, 3]⟩), (38, ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩), (41, ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩), (43, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (44, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (45, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowWitnessOK targets pattern7 sizeOK7 2 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 3 ⟨223, (0, 1), (1, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (138321) 67108864, #[(⟨5, 223, 0, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 4, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 9, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (Nat × ReplayPermutation) := [(1, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (20, ⟨#[1, 2, 3, 0, 4, 5], #[3, 0, 1, 2, 4, 5]⟩), (22, ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩), (25, ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩), (28, ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩), (30, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (32, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (35, ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩), (37, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (34, ⟨#[2, 3, 4, 0, 1, 5], #[3, 4, 0, 1, 2, 5]⟩), (39, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (40, ⟨#[1, 0, 5, 2, 4, 3], #[1, 0, 3, 5, 4, 2]⟩), (42, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (41, ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩), (43, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (44, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (45, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowWitnessOK targets pattern8 sizeOK8 3 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  replayPatternAt 3 ⟨223, (0, 1), (1, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (3281) 2097152, #[(⟨5, 223, 0, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 6, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 9, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (Nat × ReplayPermutation) := [(0, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (21, ⟨#[1, 3, 2, 4, 0, 5], #[4, 0, 2, 1, 3, 5]⟩), (23, ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩), (31, ⟨#[2, 0, 3, 4, 1, 5], #[1, 4, 0, 2, 3, 5]⟩), (33, ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩), (26, ⟨#[1, 3, 0, 5, 2, 4], #[2, 0, 4, 1, 5, 3]⟩), (29, ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩), (36, ⟨#[1, 2, 0, 5, 3, 4], #[2, 0, 1, 4, 5, 3]⟩), (38, ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩), (34, ⟨#[2, 3, 4, 0, 1, 5], #[3, 4, 0, 1, 2, 5]⟩), (39, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (40, ⟨#[1, 0, 5, 2, 4, 3], #[1, 0, 3, 5, 4, 2]⟩), (42, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (41, ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩), (43, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (44, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (45, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowWitnessOK targets pattern9 sizeOK9 4 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 4 ⟨703, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (145685) 33554432, #[(⟨6, 703, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43839, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (Nat × ReplayPermutation) := [(15, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (46, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩), (52, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩), (54, ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩), (66, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (60, ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩), (72, ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩), (80, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (88, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (62, ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩), (82, ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩), (74, ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩), (90, ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩), (106, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (112, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (114, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (118, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (94, ⟨#[0, 1, 2, 5, 6, 3, 4], #[0, 1, 2, 5, 6, 3, 4]⟩), (100, ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩), (102, ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩), (122, ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩), (128, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (136, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (144, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (152, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (130, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (146, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (138, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (154, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (158, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (164, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (166, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (170, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowWitnessOK targets pattern10 sizeOK10 0 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 4 ⟨703, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-460149) 67108864, #[(⟨6, 703, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (Nat × ReplayPermutation) := [(14, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (48, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩), (52, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩), (64, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (66, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (68, ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩), (72, ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩), (84, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (88, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (78, ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩), (82, ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩), (86, ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩), (90, ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩), (108, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (112, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (116, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (118, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (96, ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩), (100, ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩), (120, ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩), (122, ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩), (132, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (136, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (148, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (152, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (142, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (146, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (150, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (154, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (160, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (164, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (168, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (170, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowWitnessOK targets pattern11 sizeOK11 1 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 4 ⟨703, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (600947) 33554432, #[(⟨6, 703, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2927, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (Nat × ReplayPermutation) := [(13, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (50, ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩), (54, ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩), (64, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (66, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (76, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (80, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (84, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (88, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (70, ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩), (74, ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩), (86, ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩), (90, ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩), (110, ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩), (114, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (116, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (118, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (98, ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩), (102, ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩), (120, ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩), (122, ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩), (140, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (144, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (148, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (152, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (134, ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩), (138, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (150, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (154, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (162, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (166, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (168, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (170, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowWitnessOK targets pattern12 sizeOK12 2 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  replayPatternAt 4 ⟨703, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-288001) 33554432, #[(⟨6, 703, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 0, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6831, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43839, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (Nat × ReplayPermutation) := [(12, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (56, ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩), (60, ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩), (68, ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩), (72, ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩), (76, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (80, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (84, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (88, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (104, ⟨#[0, 3, 4, 1, 2, 6, 5], #[0, 3, 4, 1, 2, 6, 5]⟩), (106, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (108, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (112, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (110, ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩), (114, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (116, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (118, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (124, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (128, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (132, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (136, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (140, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (144, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (148, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (152, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (156, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (158, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (160, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (164, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (162, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (166, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (168, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (170, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowWitnessOK targets pattern13 sizeOK13 3 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 4 ⟨703, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (91425) 67108864, #[(⟨6, 703, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6831, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43839, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (Nat × ReplayPermutation) := [(11, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (58, ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩), (62, ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩), (78, ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩), (82, ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩), (70, ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩), (74, ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩), (86, ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩), (90, ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩), (104, ⟨#[0, 3, 4, 1, 2, 6, 5], #[0, 3, 4, 1, 2, 6, 5]⟩), (106, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (108, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (112, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (110, ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩), (114, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (116, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (118, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (126, ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩), (130, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (142, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (146, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (134, ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩), (138, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (150, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (154, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (156, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (158, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (160, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (164, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (162, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (166, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (168, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (170, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowWitnessOK targets pattern14 sizeOK14 4 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 4 ⟨703, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (1069561) 67108864, #[(⟨6, 703, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42103, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (Nat × ReplayPermutation) := [(10, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (92, ⟨#[0, 1, 2, 5, 6, 3, 4], #[0, 1, 2, 5, 6, 3, 4]⟩), (94, ⟨#[0, 1, 2, 5, 6, 3, 4], #[0, 1, 2, 5, 6, 3, 4]⟩), (96, ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩), (100, ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩), (98, ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩), (102, ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩), (120, ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩), (122, ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩), (124, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (128, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (132, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (136, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (140, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (144, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (148, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (152, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (126, ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩), (130, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (142, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (146, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (134, ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩), (138, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (150, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (154, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (156, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (158, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (160, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (164, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (162, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (166, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (168, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (170, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowWitnessOK targets pattern15 sizeOK15 5 witnesses15 row15 = true := by
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 5 row15
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK15)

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

end EN.Certificate.ReplayDegreeRows.Rows06112
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06128

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys0 : List PatternKey := [⟨5, 223, 0, 6, #[1, 0, 0, 0, 1]⟩, ⟨5, 223, 0, 6, #[1, 0, 0, 1, 0]⟩, ⟨5, 223, 0, 6, #[1, 0, 1, 0, 0]⟩, ⟨5, 223, 0, 6, #[1, 1, 0, 0, 0]⟩, ⟨5, 223, 0, 6, #[2, 0, 0, 0, 0]⟩, ⟨5, 223, 0, 7, #[1, 0, 0, 0, 1]⟩, ⟨5, 223, 0, 7, #[1, 0, 0, 1, 0]⟩, ⟨5, 223, 0, 7, #[1, 0, 1, 0, 0]⟩, ⟨5, 223, 0, 7, #[1, 1, 0, 0, 0]⟩, ⟨5, 223, 0, 7, #[2, 0, 0, 0, 0]⟩]

theorem keysOK0 : canonicalTargetsOK (223 : ActiveMask 3) keys0 = true := by
  decide +kernel

def targetPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys0, canonicalTargetsOK_sound (223 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK0⟩

def keys1 : List PatternKey := [⟨6, 703, 0, 7, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 703, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 703, 0, 7, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 703, 0, 7, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 703, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 703, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 703, 0, 9, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK1 : canonicalTargetsOK (703 : ActiveMask 4) keys1 = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, canonicalTargetsOK_sound (703 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK1⟩

def keys2 : List PatternKey := [⟨6, 763, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 763, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 763, 3, 5, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 763, 5, 9, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK2 : canonicalTargetsOK (763 : ActiveMask 4) keys2 = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, canonicalTargetsOK_sound (763 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK2⟩

def keys3 : List PatternKey := [⟨6, 959, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 959, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 959, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 959, 1, 9, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK3 : canonicalTargetsOK (959 : ActiveMask 4) keys3 = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, canonicalTargetsOK_sound (959 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK3⟩

def keys4 : List PatternKey := [⟨6, 1781, 2, 5, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 1781, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 1781, 5, 10, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 1781, 6, 10, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK4 : canonicalTargetsOK (1781 : ActiveMask 4) keys4 = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, canonicalTargetsOK_sound (1781 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK4⟩

def keys5 : List PatternKey := [⟨6, 1887, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 1887, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 1887, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 1887, 2, 8, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK5 : canonicalTargetsOK (1887 : ActiveMask 4) keys5 = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, canonicalTargetsOK_sound (1887 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK5⟩

def keys6 : List PatternKey := [⟨6, 1915, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 1915, 0, 9, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK6 : canonicalTargetsOK (1915 : ActiveMask 4) keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, canonicalTargetsOK_sound (1915 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK6⟩

def keys7 : List PatternKey := [⟨6, 1917, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 1917, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 1917, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 1917, 6, 9, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK7 : canonicalTargetsOK (1917 : ActiveMask 4) keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, canonicalTargetsOK_sound (1917 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK7⟩

def keys8 : List PatternKey := [⟨6, 1919, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 1919, 0, 10, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK8 : canonicalTargetsOK (1919 : ActiveMask 4) keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, canonicalTargetsOK_sound (1919 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK8⟩

def keys9 : List PatternKey := [⟨6, 2015, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 2015, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 2015, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 2015, 2, 9, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK9 : canonicalTargetsOK (2015 : ActiveMask 4) keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, canonicalTargetsOK_sound (2015 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK9⟩

def keys10 : List PatternKey := [⟨6, 5943, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 5943, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5943, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 5943, 1, 8, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK10 : canonicalTargetsOK (5943 : ActiveMask 4) keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, canonicalTargetsOK_sound (5943 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK10⟩

def keys11 : List PatternKey := [⟨6, 5951, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5951, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5951, 1, 8, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5951, 1, 9, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK11 : canonicalTargetsOK (5951 : ActiveMask 4) keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, canonicalTargetsOK_sound (5951 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK11⟩

def keys12 : List PatternKey := [⟨6, 6010, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6010, 3, 10, #[0, 0, 1, 0, 0, 0]⟩]

theorem keysOK12 : canonicalTargetsOK (6010 : ActiveMask 4) keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, canonicalTargetsOK_sound (6010 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK12⟩

def keys13 : List PatternKey := [⟨6, 6011, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6011, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6011, 1, 8, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6011, 1, 10, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK13 : canonicalTargetsOK (6011 : ActiveMask 4) keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, canonicalTargetsOK_sound (6011 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK13⟩

def keys14 : List PatternKey := [⟨6, 6015, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6015, 0, 10, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6015, 1, 8, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6015, 1, 10, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK14 : canonicalTargetsOK (6015 : ActiveMask 4) keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, canonicalTargetsOK_sound (6015 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK14⟩

def keys15 : List PatternKey := [⟨6, 7071, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7071, 0, 11, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK15 : canonicalTargetsOK (7071 : ActiveMask 4) keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, canonicalTargetsOK_sound (7071 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK15⟩

def keys16 : List PatternKey := [⟨6, 7101, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7101, 0, 11, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7101, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7101, 3, 12, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK16 : canonicalTargetsOK (7101 : ActiveMask 4) keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, canonicalTargetsOK_sound (7101 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK16⟩

def keys17 : List PatternKey := [⟨6, 7103, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7103, 0, 12, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7103, 2, 11, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7103, 2, 12, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK17 : canonicalTargetsOK (7103 : ActiveMask 4) keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, canonicalTargetsOK_sound (7103 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK17⟩

def keys18 : List PatternKey := [⟨6, 7166, 1, 11, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7166, 1, 12, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK18 : canonicalTargetsOK (7166 : ActiveMask 4) keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, canonicalTargetsOK_sound (7166 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK18⟩

def keys19 : List PatternKey := [⟨6, 7167, 1, 11, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7167, 1, 12, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK19 : canonicalTargetsOK (7167 : ActiveMask 4) keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, canonicalTargetsOK_sound (7167 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK19⟩

def keys20 : List PatternKey := [⟨7, 2431, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : indexedTargetsOK_seven (2431 : ActiveMask 5) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, indexedTargetsOK_seven_sound (2431 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK20⟩

def keys21 : List PatternKey := [⟨7, 2927, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2927, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : indexedTargetsOK_seven (2927 : ActiveMask 5) keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, indexedTargetsOK_seven_sound (2927 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK21⟩

def keys22 : List PatternKey := [⟨7, 2943, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2943, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : indexedTargetsOK_seven (2943 : ActiveMask 5) keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, indexedTargetsOK_seven_sound (2943 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK22⟩

def keys23 : List PatternKey := [⟨7, 6831, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6831, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : indexedTargetsOK_seven (6831 : ActiveMask 5) keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, indexedTargetsOK_seven_sound (6831 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK23⟩

def keys24 : List PatternKey := [⟨7, 6847, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6847, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK24 : indexedTargetsOK_seven (6847 : ActiveMask 5) keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, indexedTargetsOK_seven_sound (6847 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK24⟩

def keys25 : List PatternKey := [⟨7, 6907, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK25 : indexedTargetsOK_seven (6907 : ActiveMask 5) keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, indexedTargetsOK_seven_sound (6907 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK25⟩

def keys26 : List PatternKey := [⟨7, 6911, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK26 : indexedTargetsOK_seven (6911 : ActiveMask 5) keys26 = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, indexedTargetsOK_seven_sound (6911 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK26⟩

def keys27 : List PatternKey := [⟨7, 7095, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7095, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK27 : indexedTargetsOK_seven (7095 : ActiveMask 5) keys27 = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, indexedTargetsOK_seven_sound (7095 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK27⟩

def keys28 : List PatternKey := [⟨7, 7103, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7103, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK28 : indexedTargetsOK_seven (7103 : ActiveMask 5) keys28 = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, indexedTargetsOK_seven_sound (7103 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK28⟩

def keys29 : List PatternKey := [⟨7, 39543, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39543, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK29 : indexedTargetsOK_seven (39543 : ActiveMask 5) keys29 = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, indexedTargetsOK_seven_sound (39543 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK29⟩

def keys30 : List PatternKey := [⟨7, 39551, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39551, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK30 : indexedTargetsOK_seven (39551 : ActiveMask 5) keys30 = true := by
  decide +kernel

def targetPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys30, indexedTargetsOK_seven_sound (39551 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK30⟩

def keys31 : List PatternKey := [⟨7, 39675, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39675, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK31 : indexedTargetsOK_seven (39675 : ActiveMask 5) keys31 = true := by
  decide +kernel

def targetPart31 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys31, indexedTargetsOK_seven_sound (39675 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK31⟩

def keys32 : List PatternKey := [⟨7, 39679, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39679, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK32 : indexedTargetsOK_seven (39679 : ActiveMask 5) keys32 = true := by
  decide +kernel

def targetPart32 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys32, indexedTargetsOK_seven_sound (39679 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK32⟩

def keys33 : List PatternKey := [⟨7, 42103, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK33 : indexedTargetsOK_seven (42103 : ActiveMask 5) keys33 = true := by
  decide +kernel

def targetPart33 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys33, indexedTargetsOK_seven_sound (42103 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK33⟩

def keys34 : List PatternKey := [⟨7, 42111, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK34 : indexedTargetsOK_seven (42111 : ActiveMask 5) keys34 = true := by
  decide +kernel

def targetPart34 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys34, indexedTargetsOK_seven_sound (42111 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK34⟩

def keys35 : List PatternKey := [⟨7, 42235, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42235, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK35 : indexedTargetsOK_seven (42235 : ActiveMask 5) keys35 = true := by
  decide +kernel

def targetPart35 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys35, indexedTargetsOK_seven_sound (42235 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK35⟩

def keys36 : List PatternKey := [⟨7, 42239, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42239, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK36 : indexedTargetsOK_seven (42239 : ActiveMask 5) keys36 = true := by
  decide +kernel

def targetPart36 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys36, indexedTargetsOK_seven_sound (42239 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK36⟩

def keys37 : List PatternKey := [⟨7, 43823, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK37 : indexedTargetsOK_seven (43823 : ActiveMask 5) keys37 = true := by
  decide +kernel

def targetPart37 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys37, indexedTargetsOK_seven_sound (43823 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK37⟩

def keys38 : List PatternKey := [⟨7, 43839, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK38 : indexedTargetsOK_seven (43839 : ActiveMask 5) keys38 = true := by
  decide +kernel

def targetPart38 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys38, indexedTargetsOK_seven_sound (43839 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK38⟩

def keys39 : List PatternKey := [⟨7, 43901, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43901, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK39 : indexedTargetsOK_seven (43901 : ActiveMask 5) keys39 = true := by
  decide +kernel

def targetPart39 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys39, indexedTargetsOK_seven_sound (43901 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK39⟩

def keys40 : List PatternKey := [⟨7, 43903, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43903, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK40 : indexedTargetsOK_seven (43903 : ActiveMask 5) keys40 = true := by
  decide +kernel

def targetPart40 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys40, indexedTargetsOK_seven_sound (43903 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK40⟩

def keys41 : List PatternKey := [⟨7, 44030, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK41 : indexedTargetsOK_seven (44030 : ActiveMask 5) keys41 = true := by
  decide +kernel

def targetPart41 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys41, indexedTargetsOK_seven_sound (44030 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK41⟩

def keys42 : List PatternKey := [⟨7, 44031, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK42 : indexedTargetsOK_seven (44031 : ActiveMask 5) keys42 = true := by
  decide +kernel

def targetPart42 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys42, indexedTargetsOK_seven_sound (44031 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK42⟩

def keys43 : List PatternKey := [⟨7, 44283, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK43 : indexedTargetsOK_seven (44283 : ActiveMask 5) keys43 = true := by
  decide +kernel

def targetPart43 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys43, indexedTargetsOK_seven_sound (44283 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK43⟩

def keys44 : List PatternKey := [⟨7, 44287, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK44 : indexedTargetsOK_seven (44287 : ActiveMask 5) keys44 = true := by
  decide +kernel

def targetPart44 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys44, indexedTargetsOK_seven_sound (44287 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK44⟩

def keys45 : List PatternKey := [⟨7, 44349, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44349, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK45 : indexedTargetsOK_seven (44349 : ActiveMask 5) keys45 = true := by
  decide +kernel

def targetPart45 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys45, indexedTargetsOK_seven_sound (44349 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK45⟩

def keys46 : List PatternKey := [⟨7, 44351, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44351, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK46 : indexedTargetsOK_seven (44351 : ActiveMask 5) keys46 = true := by
  decide +kernel

def targetPart46 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys46, indexedTargetsOK_seven_sound (44351 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK46⟩

def keys47 : List PatternKey := [⟨7, 44413, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44413, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK47 : indexedTargetsOK_seven (44413 : ActiveMask 5) keys47 = true := by
  decide +kernel

def targetPart47 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys47, indexedTargetsOK_seven_sound (44413 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK47⟩

def keys48 : List PatternKey := [⟨7, 44415, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44415, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK48 : indexedTargetsOK_seven (44415 : ActiveMask 5) keys48 = true := by
  decide +kernel

def targetPart48 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys48, indexedTargetsOK_seven_sound (44415 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK48⟩

def keys49 : List PatternKey := [⟨7, 44478, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44478, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK49 : indexedTargetsOK_seven (44478 : ActiveMask 5) keys49 = true := by
  decide +kernel

def targetPart49 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys49, indexedTargetsOK_seven_sound (44478 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK49⟩

def keys50 : List PatternKey := [⟨7, 44479, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44479, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK50 : indexedTargetsOK_seven (44479 : ActiveMask 5) keys50 = true := by
  decide +kernel

def targetPart50 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys50, indexedTargetsOK_seven_sound (44479 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK50⟩

def keys51 : List PatternKey := [⟨7, 44542, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44542, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK51 : indexedTargetsOK_seven (44542 : ActiveMask 5) keys51 = true := by
  decide +kernel

def targetPart51 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys51, indexedTargetsOK_seven_sound (44542 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK51⟩

def keys52 : List PatternKey := [⟨7, 44543, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44543, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK52 : indexedTargetsOK_seven (44543 : ActiveMask 5) keys52 = true := by
  decide +kernel

def targetPart52 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys52, indexedTargetsOK_seven_sound (44543 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK52⟩

def keys53 : List PatternKey := [⟨7, 44862, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK53 : indexedTargetsOK_seven (44862 : ActiveMask 5) keys53 = true := by
  decide +kernel

def targetPart53 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys53, indexedTargetsOK_seven_sound (44862 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK53⟩

def keys54 : List PatternKey := [⟨7, 44863, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK54 : indexedTargetsOK_seven (44863 : ActiveMask 5) keys54 = true := by
  decide +kernel

def targetPart54 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys54, indexedTargetsOK_seven_sound (44863 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK54⟩

def keys55 : List PatternKey := [⟨7, 44926, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44926, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK55 : indexedTargetsOK_seven (44926 : ActiveMask 5) keys55 = true := by
  decide +kernel

def targetPart55 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys55, indexedTargetsOK_seven_sound (44926 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK55⟩

def keys56 : List PatternKey := [⟨7, 44927, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44927, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK56 : indexedTargetsOK_seven (44927 : ActiveMask 5) keys56 = true := by
  decide +kernel

def targetPart56 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys56, indexedTargetsOK_seven_sound (44927 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK56⟩

def keys57 : List PatternKey := [⟨7, 45054, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK57 : indexedTargetsOK_seven (45054 : ActiveMask 5) keys57 = true := by
  decide +kernel

def targetPart57 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys57, indexedTargetsOK_seven_sound (45054 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK57⟩

def keys58 : List PatternKey := [⟨7, 45055, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK58 : indexedTargetsOK_seven (45055 : ActiveMask 5) keys58 = true := by
  decide +kernel

def targetPart58 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys58, indexedTargetsOK_seven_sound (45055 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK58⟩

def targetParts : List {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  [targetPart0, targetPart1, targetPart2, targetPart3, targetPart4, targetPart5, targetPart6, targetPart7, targetPart8, targetPart9, targetPart10, targetPart11, targetPart12, targetPart13, targetPart14, targetPart15, targetPart16, targetPart17, targetPart18, targetPart19, targetPart20, targetPart21, targetPart22, targetPart23, targetPart24, targetPart25, targetPart26, targetPart27, targetPart28, targetPart29, targetPart30, targetPart31, targetPart32, targetPart33, targetPart34, targetPart35, targetPart36, targetPart37, targetPart38, targetPart39, targetPart40, targetPart41, targetPart42, targetPart43, targetPart44, targetPart45, targetPart46, targetPart47, targetPart48, targetPart49, targetPart50, targetPart51, targetPart52, targetPart53, targetPart54, targetPart55, targetPart56, targetPart57, targetPart58]

def targets : Array PatternKey := (targetParts.flatMap Subtype.val).toArray

theorem targetsValid : ∀ k ∈ targets.toList, ∃ K, serialize K = k := by
  intro k hk
  simp only [targets, List.toList_toArray, List.mem_flatMap] at hk
  obtain ⟨part, _, hk⟩ := hk
  exact part.property k hk

def pattern0 : Pattern :=
  replayPatternAt 3 ⟨223, (0, 1), (1, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-390105) 33554432, #[(⟨5, 223, 0, 6, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 6, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 11, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (Nat × ReplayPermutation) := [(4, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (15, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (21, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (24, ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩), (39, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (29, ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩), (41, ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩), (49, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (59, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (31, ⟨#[0, 3, 2, 4, 1, 5], #[0, 4, 2, 1, 3, 5]⟩), (52, ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩), (44, ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩), (62, ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩), (63, ⟨#[0, 1, 5, 2, 4, 3], #[0, 1, 3, 5, 4, 2]⟩), (69, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (72, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (75, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowWitnessOK targets pattern0 sizeOK0 0 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 3 ⟨223, (0, 1), (1, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-794629) 67108864, #[(⟨5, 223, 0, 6, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 6, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 11, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (Nat × ReplayPermutation) := [(3, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (17, ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩), (21, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (33, ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩), (39, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (35, ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩), (41, ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩), (55, ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩), (59, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (45, ⟨#[2, 0, 3, 4, 1, 5], #[1, 4, 0, 2, 3, 5]⟩), (52, ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩), (58, ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩), (62, ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩), (65, ⟨#[1, 0, 5, 2, 4, 3], #[1, 0, 3, 5, 4, 2]⟩), (69, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (73, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (75, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowWitnessOK targets pattern1 sizeOK1 1 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 3 ⟨223, (0, 1), (1, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-271211) 16777216, #[(⟨5, 223, 0, 6, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 6, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 11, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (Nat × ReplayPermutation) := [(2, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (20, ⟨#[1, 2, 0, 4, 3, 5], #[2, 0, 1, 4, 3, 5]⟩), (24, ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩), (33, ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩), (39, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (46, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (49, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (55, ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩), (59, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (38, ⟨#[1, 3, 0, 5, 2, 4], #[2, 0, 4, 1, 5, 3]⟩), (44, ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩), (58, ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩), (62, ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩), (68, ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩), (72, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (73, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (75, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowWitnessOK targets pattern2 sizeOK2 2 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 3 ⟨223, (0, 1), (1, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-832179) 67108864, #[(⟨5, 223, 0, 6, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 6, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 5, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 11, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (Nat × ReplayPermutation) := [(1, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (27, ⟨#[1, 2, 3, 0, 4, 5], #[3, 0, 1, 2, 4, 5]⟩), (29, ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩), (35, ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩), (41, ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩), (46, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (49, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (55, ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩), (59, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (54, ⟨#[2, 4, 3, 1, 0, 5], #[4, 3, 0, 2, 1, 5]⟩), (63, ⟨#[0, 1, 5, 2, 4, 3], #[0, 1, 3, 5, 4, 2]⟩), (65, ⟨#[1, 0, 5, 2, 4, 3], #[1, 0, 3, 5, 4, 2]⟩), (69, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (68, ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩), (72, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (73, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (75, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowWitnessOK targets pattern3 sizeOK3 3 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 3 ⟨223, (0, 1), (1, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-754169) 67108864, #[(⟨5, 223, 0, 6, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 6, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 11, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (Nat × ReplayPermutation) := [(0, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (26, ⟨#[1, 3, 2, 4, 0, 5], #[4, 0, 2, 1, 3, 5]⟩), (31, ⟨#[0, 3, 2, 4, 1, 5], #[0, 4, 2, 1, 3, 5]⟩), (45, ⟨#[2, 0, 3, 4, 1, 5], #[1, 4, 0, 2, 3, 5]⟩), (52, ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩), (38, ⟨#[1, 3, 0, 5, 2, 4], #[2, 0, 4, 1, 5, 3]⟩), (44, ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩), (58, ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩), (62, ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩), (54, ⟨#[2, 4, 3, 1, 0, 5], #[4, 3, 0, 2, 1, 5]⟩), (63, ⟨#[0, 1, 5, 2, 4, 3], #[0, 1, 3, 5, 4, 2]⟩), (65, ⟨#[1, 0, 5, 2, 4, 3], #[1, 0, 3, 5, 4, 2]⟩), (69, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (68, ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩), (72, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (73, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (75, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowWitnessOK targets pattern4 sizeOK4 4 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 4 ⟨703, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-1247685) 67108864, #[(⟨6, 703, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43839, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (Nat × ReplayPermutation) := [(15, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (77, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩), (80, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩), (81, ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩), (87, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (84, ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩), (90, ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩), (94, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (98, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (85, ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩), (95, ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩), (91, ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩), (99, ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩), (107, ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩), (110, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (111, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (113, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (101, ⟨#[0, 1, 2, 5, 6, 3, 4], #[0, 1, 2, 5, 6, 3, 4]⟩), (104, ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩), (105, ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩), (115, ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩), (118, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (122, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (126, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (130, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (119, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (127, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (123, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (131, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (133, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (136, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (137, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (139, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowWitnessOK targets pattern5 sizeOK5 0 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 4 ⟨703, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (32407) 8388608, #[(⟨6, 703, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (Nat × ReplayPermutation) := [(14, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (78, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩), (80, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩), (86, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (87, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (88, ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩), (90, ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩), (96, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (98, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (93, ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩), (95, ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩), (97, ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩), (99, ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩), (108, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (110, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (112, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (113, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (102, ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩), (104, ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩), (114, ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩), (115, ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩), (120, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (122, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (128, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (130, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (125, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (127, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (129, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (131, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (134, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (136, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (138, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (139, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowWitnessOK targets pattern6 sizeOK6 1 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  replayPatternAt 4 ⟨703, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (14875) 67108864, #[(⟨6, 703, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 0, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2927, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (Nat × ReplayPermutation) := [(13, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (79, ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩), (81, ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩), (86, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (87, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (92, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (94, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (96, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (98, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (89, ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩), (91, ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩), (97, ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩), (99, ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩), (109, ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩), (111, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (112, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (113, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (103, ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩), (105, ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩), (114, ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩), (115, ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩), (124, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (126, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (128, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (130, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (121, ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩), (123, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (129, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (131, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (135, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (137, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (138, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (139, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowWitnessOK targets pattern7 sizeOK7 2 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 4 ⟨703, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (-186003) 67108864, #[(⟨6, 703, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 0, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6831, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43839, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (Nat × ReplayPermutation) := [(12, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (82, ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩), (84, ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩), (88, ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩), (90, ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩), (92, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (94, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (96, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (98, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (106, ⟨#[0, 3, 4, 1, 2, 6, 5], #[0, 3, 4, 1, 2, 6, 5]⟩), (107, ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩), (108, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (110, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (109, ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩), (111, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (112, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (113, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (116, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (118, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (120, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (122, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (124, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (126, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (128, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (130, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (132, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (133, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (134, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (136, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (135, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (137, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (138, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (139, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowWitnessOK targets pattern8 sizeOK8 3 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  replayPatternAt 4 ⟨703, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (-185669) 33554432, #[(⟨6, 703, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6831, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43839, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (Nat × ReplayPermutation) := [(11, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (83, ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩), (85, ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩), (93, ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩), (95, ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩), (89, ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩), (91, ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩), (97, ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩), (99, ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩), (106, ⟨#[0, 3, 4, 1, 2, 6, 5], #[0, 3, 4, 1, 2, 6, 5]⟩), (107, ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩), (108, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (110, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (109, ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩), (111, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (112, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (113, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (117, ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩), (119, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (125, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (127, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (121, ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩), (123, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (129, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (131, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (132, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (133, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (134, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (136, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (135, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (137, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (138, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (139, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowWitnessOK targets pattern9 sizeOK9 4 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 4 ⟨703, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-1435301) 67108864, #[(⟨6, 703, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 703, 0, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42103, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44351, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45055, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (Nat × ReplayPermutation) := [(10, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (100, ⟨#[0, 1, 2, 5, 6, 3, 4], #[0, 1, 2, 5, 6, 3, 4]⟩), (101, ⟨#[0, 1, 2, 5, 6, 3, 4], #[0, 1, 2, 5, 6, 3, 4]⟩), (102, ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩), (104, ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩), (103, ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩), (105, ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩), (114, ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩), (115, ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩), (116, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (118, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (120, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (122, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (124, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (126, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (128, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (130, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (117, ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩), (119, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (125, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (127, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (121, ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩), (123, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (129, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (131, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (132, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (133, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (134, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (136, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (135, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (137, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (138, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (139, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowWitnessOK targets pattern10 sizeOK10 5 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 3 ⟨223, (0, 1), (2, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-2678109) 67108864, #[(⟨5, 223, 0, 7, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 7, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (Nat × ReplayPermutation) := [(9, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (16, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (22, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (23, ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩), (40, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (30, ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩), (42, ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩), (50, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (60, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (32, ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩), (51, ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩), (43, ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩), (61, ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩), (64, ⟨#[0, 1, 5, 2, 4, 3], #[0, 1, 3, 5, 4, 2]⟩), (70, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (71, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (76, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowWitnessOK targets pattern11 sizeOK11 0 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 3 ⟨223, (0, 1), (2, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (-4191469) 67108864, #[(⟨5, 223, 0, 7, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 7, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 1, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (Nat × ReplayPermutation) := [(8, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (18, ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩), (22, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (34, ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩), (40, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (36, ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩), (42, ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩), (56, ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩), (60, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (48, ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩), (51, ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩), (57, ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩), (61, ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩), (66, ⟨#[1, 0, 5, 2, 4, 3], #[1, 0, 3, 5, 4, 2]⟩), (70, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (74, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (76, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowWitnessOK targets pattern12 sizeOK12 1 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  replayPatternAt 3 ⟨223, (0, 1), (2, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-700325) 67108864, #[(⟨5, 223, 0, 7, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 7, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 3, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (Nat × ReplayPermutation) := [(7, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (19, ⟨#[1, 2, 0, 4, 3, 5], #[2, 0, 1, 4, 3, 5]⟩), (23, ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩), (34, ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩), (40, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (47, ⟨#[2, 3, 0, 1, 4, 5], #[2, 3, 0, 1, 4, 5]⟩), (50, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (56, ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩), (60, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (37, ⟨#[1, 3, 0, 5, 2, 4], #[2, 0, 4, 1, 5, 3]⟩), (43, ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩), (57, ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩), (61, ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩), (67, ⟨#[1, 5, 0, 4, 2, 3], #[2, 0, 4, 5, 3, 1]⟩), (71, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (74, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (76, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowWitnessOK targets pattern13 sizeOK13 2 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 3 ⟨223, (0, 1), (2, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (-862391) 67108864, #[(⟨5, 223, 0, 7, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 7, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 2, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (Nat × ReplayPermutation) := [(6, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (25, ⟨#[1, 2, 3, 0, 4, 5], #[3, 0, 1, 2, 4, 5]⟩), (30, ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩), (36, ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩), (42, ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩), (47, ⟨#[2, 3, 0, 1, 4, 5], #[2, 3, 0, 1, 4, 5]⟩), (50, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (56, ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩), (60, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (53, ⟨#[2, 3, 4, 0, 1, 5], #[3, 4, 0, 1, 2, 5]⟩), (64, ⟨#[0, 1, 5, 2, 4, 3], #[0, 1, 3, 5, 4, 2]⟩), (66, ⟨#[1, 0, 5, 2, 4, 3], #[1, 0, 3, 5, 4, 2]⟩), (70, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (67, ⟨#[1, 5, 0, 4, 2, 3], #[2, 0, 4, 5, 3, 1]⟩), (71, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (74, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (76, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowWitnessOK targets pattern14 sizeOK14 3 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 3 ⟨223, (0, 1), (2, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-1227859) 33554432, #[(⟨5, 223, 0, 7, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 7, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 6, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 1, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (Nat × ReplayPermutation) := [(5, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (28, ⟨#[1, 3, 2, 4, 0, 5], #[4, 0, 2, 1, 3, 5]⟩), (32, ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩), (48, ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩), (51, ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩), (37, ⟨#[1, 3, 0, 5, 2, 4], #[2, 0, 4, 1, 5, 3]⟩), (43, ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩), (57, ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩), (61, ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩), (53, ⟨#[2, 3, 4, 0, 1, 5], #[3, 4, 0, 1, 2, 5]⟩), (64, ⟨#[0, 1, 5, 2, 4, 3], #[0, 1, 3, 5, 4, 2]⟩), (66, ⟨#[1, 0, 5, 2, 4, 3], #[1, 0, 3, 5, 4, 2]⟩), (70, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (67, ⟨#[1, 5, 0, 4, 2, 3], #[2, 0, 4, 5, 3, 1]⟩), (71, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (74, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (76, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowWitnessOK targets pattern15 sizeOK15 4 witnesses15 row15 = true := by
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 4 row15
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK15)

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

end EN.Certificate.ReplayDegreeRows.Rows06128
end
