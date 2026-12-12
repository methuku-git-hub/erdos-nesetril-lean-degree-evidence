module

public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows01024

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys0 : List PatternKey := [⟨5, 207, 0, 1, #[0, 0, 0, 0, 1]⟩, ⟨5, 207, 0, 3, #[0, 0, 0, 0, 1]⟩, ⟨5, 207, 0, 3, #[0, 0, 0, 1, 0]⟩, ⟨5, 207, 0, 3, #[1, 0, 0, 0, 0]⟩, ⟨5, 207, 0, 6, #[0, 0, 0, 0, 1]⟩, ⟨5, 207, 0, 6, #[0, 0, 0, 1, 0]⟩, ⟨5, 207, 0, 6, #[0, 1, 0, 0, 0]⟩, ⟨5, 207, 0, 6, #[1, 0, 0, 0, 0]⟩, ⟨5, 207, 0, 7, #[0, 0, 0, 0, 1]⟩, ⟨5, 207, 0, 7, #[0, 0, 0, 1, 0]⟩, ⟨5, 207, 0, 7, #[0, 1, 0, 0, 0]⟩, ⟨5, 207, 0, 7, #[1, 0, 0, 0, 0]⟩]

theorem keysOK0 : canonicalTargetsOK (207 : ActiveMask 3) keys0 = true := by
  decide +kernel

def targetPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys0, canonicalTargetsOK_sound (207 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK0⟩

def keys1 : List PatternKey := [⟨6, 671, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 671, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 671, 0, 9, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK1 : canonicalTargetsOK (671 : ActiveMask 4) keys1 = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, canonicalTargetsOK_sound (671 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK1⟩

def keys2 : List PatternKey := [⟨6, 761, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 761, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 761, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 761, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 761, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 761, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 761, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 761, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 761, 7, 9, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK2 : canonicalTargetsOK (761 : ActiveMask 4) keys2 = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, canonicalTargetsOK_sound (761 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK2⟩

def keys3 : List PatternKey := [⟨6, 927, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 927, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 927, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 927, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 927, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 927, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 927, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 927, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 927, 3, 9, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK3 : canonicalTargetsOK (927 : ActiveMask 4) keys3 = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, canonicalTargetsOK_sound (927 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK3⟩

def keys4 : List PatternKey := [⟨6, 1883, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1883, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1883, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1883, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1883, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1883, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1883, 3, 10, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK4 : canonicalTargetsOK (1883 : ActiveMask 4) keys4 = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, canonicalTargetsOK_sound (1883 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK4⟩

def keys5 : List PatternKey := [⟨6, 1887, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1887, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1887, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1887, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1887, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1887, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1887, 3, 10, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK5 : canonicalTargetsOK (1887 : ActiveMask 4) keys5 = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, canonicalTargetsOK_sound (1887 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK5⟩

def keys6 : List PatternKey := [⟨6, 5911, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5911, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5911, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5911, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5911, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5911, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5911, 1, 9, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK6 : canonicalTargetsOK (5911 : ActiveMask 4) keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, canonicalTargetsOK_sound (5911 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK6⟩

def keys7 : List PatternKey := [⟨6, 5919, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5919, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5919, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5919, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5919, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5919, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5919, 1, 9, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK7 : canonicalTargetsOK (5919 : ActiveMask 4) keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, canonicalTargetsOK_sound (5919 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK7⟩

def keys8 : List PatternKey := [⟨6, 5949, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5949, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5949, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5949, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5949, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5949, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5949, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5949, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5949, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5949, 4, 12, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK8 : canonicalTargetsOK (5949 : ActiveMask 4) keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, canonicalTargetsOK_sound (5949 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK8⟩

def keys9 : List PatternKey := [⟨6, 5951, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5951, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5951, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5951, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5951, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5951, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5951, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5951, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5951, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5951, 4, 12, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK9 : canonicalTargetsOK (5951 : ActiveMask 4) keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, canonicalTargetsOK_sound (5951 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK9⟩

def keys10 : List PatternKey := [⟨6, 6654, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6654, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6654, 1, 11, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6654, 1, 12, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK10 : canonicalTargetsOK (6654 : ActiveMask 4) keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, canonicalTargetsOK_sound (6654 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK10⟩

def keys11 : List PatternKey := [⟨6, 6655, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6655, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6655, 1, 11, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6655, 1, 12, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK11 : canonicalTargetsOK (6655 : ActiveMask 4) keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, canonicalTargetsOK_sound (6655 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK11⟩

def targetParts : List {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  [targetPart0, targetPart1, targetPart2, targetPart3, targetPart4, targetPart5, targetPart6, targetPart7, targetPart8, targetPart9, targetPart10, targetPart11]

def targets : Array PatternKey := (targetParts.flatMap Subtype.val).toArray

theorem targetsValid : ∀ k ∈ targets.toList, ∃ K, serialize K = k := by
  intro k hk
  simp only [targets, List.toList_toArray, List.mem_flatMap] at hk
  obtain ⟨part, _, hk⟩ := hk
  exact part.property k hk

def pattern0 : Pattern :=
  replayPatternAt 3 ⟨207, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-3031253) 67108864, #[(⟨5, 207, 0, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 207, 0, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 761, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5951, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6654, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (Nat × ReplayPermutation) := [(0, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (21, ⟨#[1, 2, 4, 0, 3, 5], #[3, 0, 1, 4, 2, 5]⟩), (28, ⟨#[0, 2, 4, 1, 3, 5], #[0, 3, 1, 4, 2, 5]⟩), (33, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (40, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (47, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (54, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (61, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (71, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (37, ⟨#[0, 4, 5, 1, 2, 3], #[0, 3, 4, 5, 1, 2]⟩), (44, ⟨#[0, 4, 5, 1, 2, 3], #[0, 3, 4, 5, 1, 2]⟩), (66, ⟨#[0, 3, 5, 1, 4, 2], #[0, 3, 5, 1, 4, 2]⟩), (76, ⟨#[0, 3, 5, 1, 4, 2], #[0, 3, 5, 1, 4, 2]⟩), (66, ⟨#[0, 5, 3, 4, 1, 2], #[0, 4, 5, 2, 3, 1]⟩), (76, ⟨#[0, 5, 3, 4, 1, 2], #[0, 4, 5, 2, 3, 1]⟩), (81, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (85, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowWitnessOK targets pattern0 sizeOK0 3 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 3 ⟨207, (0, 1), (0, 4), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-2070677) 67108864, #[(⟨5, 207, 0, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 207, 0, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 927, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1887, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -4), (⟨6, 5919, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5919, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6655, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (Nat × ReplayPermutation) := [(3, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (12, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (24, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (27, ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩), (41, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (27, ⟨#[0, 2, 4, 1, 3, 5], #[0, 3, 1, 4, 2, 5]⟩), (41, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (55, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (72, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (24, ⟨#[0, 4, 2, 3, 1, 5], #[0, 4, 2, 3, 1, 5]⟩), (58, ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩), (41, ⟨#[0, 5, 2, 4, 1, 3], #[0, 4, 2, 5, 3, 1]⟩), (75, ⟨#[0, 3, 1, 5, 4, 2], #[0, 2, 5, 1, 4, 3]⟩), (41, ⟨#[0, 5, 4, 2, 1, 3], #[0, 4, 3, 5, 2, 1]⟩), (75, ⟨#[0, 3, 5, 1, 4, 2], #[0, 3, 5, 1, 4, 2]⟩), (72, ⟨#[0, 5, 3, 4, 1, 2], #[0, 4, 5, 2, 3, 1]⟩), (86, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowWitnessOK targets pattern1 sizeOK1 0 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 3 ⟨207, (0, 1), (0, 4), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (177045) 8388608, #[(⟨5, 207, 0, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 207, 0, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 761, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1887, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5949, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5951, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6654, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (Nat × ReplayPermutation) := [(1, ⟨#[0, 4, 2, 3, 1], #[0, 4, 2, 3, 1]⟩), (16, ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩), (24, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (34, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (41, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (34, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (41, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (62, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (72, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (51, ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩), (58, ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩), (65, ⟨#[0, 3, 1, 5, 4, 2], #[0, 2, 5, 1, 4, 3]⟩), (75, ⟨#[0, 3, 1, 5, 4, 2], #[0, 2, 5, 1, 4, 3]⟩), (65, ⟨#[0, 3, 5, 1, 4, 2], #[0, 3, 5, 1, 4, 2]⟩), (75, ⟨#[0, 3, 5, 1, 4, 2], #[0, 3, 5, 1, 4, 2]⟩), (82, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (86, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowWitnessOK targets pattern2 sizeOK2 1 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 3 ⟨207, (0, 1), (0, 4), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-3338655) 67108864, #[(⟨5, 207, 0, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 207, 0, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 761, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1887, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5911, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5951, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5949, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (Nat × ReplayPermutation) := [(2, ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩), (20, ⟨#[1, 2, 0, 4, 3, 5], #[2, 0, 1, 4, 3, 5]⟩), (27, ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩), (34, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (41, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (48, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (55, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (62, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (72, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (34, ⟨#[0, 5, 2, 4, 1, 3], #[0, 4, 2, 5, 3, 1]⟩), (41, ⟨#[0, 5, 2, 4, 1, 3], #[0, 4, 2, 5, 3, 1]⟩), (65, ⟨#[0, 3, 1, 5, 4, 2], #[0, 2, 5, 1, 4, 3]⟩), (75, ⟨#[0, 3, 1, 5, 4, 2], #[0, 2, 5, 1, 4, 3]⟩), (62, ⟨#[0, 5, 3, 4, 1, 2], #[0, 4, 5, 2, 3, 1]⟩), (72, ⟨#[0, 5, 3, 4, 1, 2], #[0, 4, 5, 2, 3, 1]⟩), (82, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (86, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowWitnessOK targets pattern3 sizeOK3 2 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 3 ⟨207, (0, 1), (0, 4), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-3338655) 67108864, #[(⟨5, 207, 0, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 207, 0, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 761, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1887, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5911, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5951, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5949, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (Nat × ReplayPermutation) := [(2, ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩), (20, ⟨#[1, 2, 0, 4, 3, 5], #[2, 0, 1, 4, 3, 5]⟩), (27, ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩), (34, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (41, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (48, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (55, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (62, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (72, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (34, ⟨#[0, 5, 2, 4, 1, 3], #[0, 4, 2, 5, 3, 1]⟩), (41, ⟨#[0, 5, 2, 4, 1, 3], #[0, 4, 2, 5, 3, 1]⟩), (65, ⟨#[0, 3, 1, 5, 4, 2], #[0, 2, 5, 1, 4, 3]⟩), (75, ⟨#[0, 3, 1, 5, 4, 2], #[0, 2, 5, 1, 4, 3]⟩), (62, ⟨#[0, 5, 3, 4, 1, 2], #[0, 4, 5, 2, 3, 1]⟩), (72, ⟨#[0, 5, 3, 4, 1, 2], #[0, 4, 5, 2, 3, 1]⟩), (82, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (86, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowWitnessOK targets pattern4 sizeOK4 2 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 3 ⟨207, (0, 1), (0, 4), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (177045) 8388608, #[(⟨5, 207, 0, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 207, 0, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 761, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1887, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5949, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5951, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5949, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (Nat × ReplayPermutation) := [(1, ⟨#[0, 4, 2, 3, 1], #[0, 4, 2, 3, 1]⟩), (16, ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩), (24, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (34, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (41, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (34, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (41, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (62, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (72, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (51, ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩), (58, ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩), (65, ⟨#[0, 3, 1, 5, 4, 2], #[0, 2, 5, 1, 4, 3]⟩), (75, ⟨#[0, 3, 1, 5, 4, 2], #[0, 2, 5, 1, 4, 3]⟩), (65, ⟨#[0, 3, 5, 1, 4, 2], #[0, 3, 5, 1, 4, 2]⟩), (75, ⟨#[0, 3, 5, 1, 4, 2], #[0, 3, 5, 1, 4, 2]⟩), (82, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (86, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨207, (0, 1), (1, 4), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-526451) 8388608, #[(⟨5, 207, 0, 6, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 207, 0, 6, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1887, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5919, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5951, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5951, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 11, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (Nat × ReplayPermutation) := [(7, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (13, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (25, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (30, ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩), (42, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (30, ⟨#[0, 2, 4, 1, 3, 5], #[0, 3, 1, 4, 2, 5]⟩), (42, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (56, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (73, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (31, ⟨#[0, 4, 2, 3, 1, 5], #[0, 4, 2, 3, 1, 5]⟩), (60, ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩), (46, ⟨#[0, 4, 1, 5, 2, 3], #[0, 2, 4, 5, 1, 3]⟩), (78, ⟨#[0, 3, 1, 5, 4, 2], #[0, 2, 5, 1, 4, 3]⟩), (46, ⟨#[0, 4, 5, 1, 2, 3], #[0, 3, 4, 5, 1, 2]⟩), (78, ⟨#[0, 3, 5, 1, 4, 2], #[0, 3, 5, 1, 4, 2]⟩), (79, ⟨#[0, 5, 3, 4, 1, 2], #[0, 4, 5, 2, 3, 1]⟩), (87, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowWitnessOK targets pattern6 sizeOK6 0 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  replayPatternAt 3 ⟨207, (0, 1), (1, 4), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (-189783) 16777216, #[(⟨5, 207, 0, 6, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 207, 0, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1887, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5949, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5951, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6654, 1, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 11, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (Nat × ReplayPermutation) := [(6, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (15, ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩), (25, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (35, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (42, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (35, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (42, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (63, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (73, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (53, ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩), (60, ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩), (68, ⟨#[0, 3, 1, 5, 4, 2], #[0, 2, 5, 1, 4, 3]⟩), (78, ⟨#[0, 3, 1, 5, 4, 2], #[0, 2, 5, 1, 4, 3]⟩), (68, ⟨#[0, 3, 5, 1, 4, 2], #[0, 3, 5, 1, 4, 2]⟩), (78, ⟨#[0, 3, 5, 1, 4, 2], #[0, 3, 5, 1, 4, 2]⟩), (83, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (87, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowWitnessOK targets pattern7 sizeOK7 1 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 3 ⟨207, (0, 1), (1, 4), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (-754837) 67108864, #[(⟨5, 207, 0, 6, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 207, 0, 6, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 761, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 11, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (Nat × ReplayPermutation) := [(5, ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩), (22, ⟨#[1, 2, 0, 4, 3, 5], #[2, 0, 1, 4, 3, 5]⟩), (30, ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩), (35, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (42, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (49, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (56, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (63, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (73, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (39, ⟨#[0, 4, 1, 5, 2, 3], #[0, 2, 4, 5, 1, 3]⟩), (46, ⟨#[0, 4, 1, 5, 2, 3], #[0, 2, 4, 5, 1, 3]⟩), (68, ⟨#[0, 3, 1, 5, 4, 2], #[0, 2, 5, 1, 4, 3]⟩), (78, ⟨#[0, 3, 1, 5, 4, 2], #[0, 2, 5, 1, 4, 3]⟩), (69, ⟨#[0, 5, 3, 4, 1, 2], #[0, 4, 5, 2, 3, 1]⟩), (79, ⟨#[0, 5, 3, 4, 1, 2], #[0, 4, 5, 2, 3, 1]⟩), (83, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (87, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowWitnessOK targets pattern8 sizeOK8 2 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  replayPatternAt 3 ⟨207, (0, 1), (1, 4), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (-754837) 67108864, #[(⟨5, 207, 0, 6, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 207, 0, 6, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 761, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 11, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (Nat × ReplayPermutation) := [(5, ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩), (22, ⟨#[1, 2, 0, 4, 3, 5], #[2, 0, 1, 4, 3, 5]⟩), (30, ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩), (35, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (42, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (49, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (56, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (63, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (73, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (39, ⟨#[0, 4, 1, 5, 2, 3], #[0, 2, 4, 5, 1, 3]⟩), (46, ⟨#[0, 4, 1, 5, 2, 3], #[0, 2, 4, 5, 1, 3]⟩), (68, ⟨#[0, 3, 1, 5, 4, 2], #[0, 2, 5, 1, 4, 3]⟩), (78, ⟨#[0, 3, 1, 5, 4, 2], #[0, 2, 5, 1, 4, 3]⟩), (69, ⟨#[0, 5, 3, 4, 1, 2], #[0, 4, 5, 2, 3, 1]⟩), (79, ⟨#[0, 5, 3, 4, 1, 2], #[0, 4, 5, 2, 3, 1]⟩), (83, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (87, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowWitnessOK targets pattern9 sizeOK9 2 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 3 ⟨207, (0, 1), (1, 4), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-1720493) 33554432, #[(⟨5, 207, 0, 6, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 207, 0, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 761, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1887, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5949, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5951, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5949, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 11, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (Nat × ReplayPermutation) := [(4, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (19, ⟨#[1, 4, 2, 3, 0, 5], #[4, 0, 2, 3, 1, 5]⟩), (31, ⟨#[0, 4, 2, 3, 1, 5], #[0, 4, 2, 3, 1, 5]⟩), (53, ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩), (60, ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩), (39, ⟨#[0, 4, 1, 5, 2, 3], #[0, 2, 4, 5, 1, 3]⟩), (46, ⟨#[0, 4, 1, 5, 2, 3], #[0, 2, 4, 5, 1, 3]⟩), (68, ⟨#[0, 3, 1, 5, 4, 2], #[0, 2, 5, 1, 4, 3]⟩), (78, ⟨#[0, 3, 1, 5, 4, 2], #[0, 2, 5, 1, 4, 3]⟩), (39, ⟨#[0, 4, 5, 1, 2, 3], #[0, 3, 4, 5, 1, 2]⟩), (46, ⟨#[0, 4, 5, 1, 2, 3], #[0, 3, 4, 5, 1, 2]⟩), (68, ⟨#[0, 3, 5, 1, 4, 2], #[0, 3, 5, 1, 4, 2]⟩), (78, ⟨#[0, 3, 5, 1, 4, 2], #[0, 3, 5, 1, 4, 2]⟩), (69, ⟨#[0, 5, 3, 4, 1, 2], #[0, 4, 5, 2, 3, 1]⟩), (79, ⟨#[0, 5, 3, 4, 1, 2], #[0, 4, 5, 2, 3, 1]⟩), (83, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (87, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowWitnessOK targets pattern10 sizeOK10 4 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 3 ⟨207, (0, 1), (2, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-3142585) 33554432, #[(⟨5, 207, 0, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 207, 0, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1887, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5919, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5951, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5951, 4, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (Nat × ReplayPermutation) := [(11, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (14, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (26, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (29, ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩), (43, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (29, ⟨#[0, 2, 4, 1, 3, 5], #[0, 3, 1, 4, 2, 5]⟩), (43, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (57, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (74, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (32, ⟨#[0, 4, 2, 3, 1, 5], #[0, 4, 2, 3, 1, 5]⟩), (59, ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩), (45, ⟨#[0, 4, 1, 5, 2, 3], #[0, 2, 4, 5, 1, 3]⟩), (77, ⟨#[0, 3, 1, 5, 4, 2], #[0, 2, 5, 1, 4, 3]⟩), (45, ⟨#[0, 4, 5, 1, 2, 3], #[0, 3, 4, 5, 1, 2]⟩), (77, ⟨#[0, 3, 5, 1, 4, 2], #[0, 3, 5, 1, 4, 2]⟩), (80, ⟨#[0, 5, 3, 4, 1, 2], #[0, 4, 5, 2, 3, 1]⟩), (88, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨207, (0, 1), (2, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (-596003) 67108864, #[(⟨5, 207, 0, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 207, 0, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1887, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5949, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5951, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6654, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (Nat × ReplayPermutation) := [(10, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (17, ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩), (26, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (36, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (43, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (36, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (43, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (64, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (74, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (52, ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩), (59, ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩), (67, ⟨#[0, 3, 1, 5, 4, 2], #[0, 2, 5, 1, 4, 3]⟩), (77, ⟨#[0, 3, 1, 5, 4, 2], #[0, 2, 5, 1, 4, 3]⟩), (67, ⟨#[0, 3, 5, 1, 4, 2], #[0, 3, 5, 1, 4, 2]⟩), (77, ⟨#[0, 3, 5, 1, 4, 2], #[0, 3, 5, 1, 4, 2]⟩), (84, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (88, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨207, (0, 1), (2, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-4536337) 67108864, #[(⟨5, 207, 0, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 207, 0, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 761, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 4, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (Nat × ReplayPermutation) := [(9, ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩), (18, ⟨#[1, 2, 0, 4, 3, 5], #[2, 0, 1, 4, 3, 5]⟩), (29, ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩), (36, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (43, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (50, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (57, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (64, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (74, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (38, ⟨#[0, 4, 1, 5, 2, 3], #[0, 2, 4, 5, 1, 3]⟩), (45, ⟨#[0, 4, 1, 5, 2, 3], #[0, 2, 4, 5, 1, 3]⟩), (67, ⟨#[0, 3, 1, 5, 4, 2], #[0, 2, 5, 1, 4, 3]⟩), (77, ⟨#[0, 3, 1, 5, 4, 2], #[0, 2, 5, 1, 4, 3]⟩), (70, ⟨#[0, 5, 3, 4, 1, 2], #[0, 4, 5, 2, 3, 1]⟩), (80, ⟨#[0, 5, 3, 4, 1, 2], #[0, 4, 5, 2, 3, 1]⟩), (84, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (88, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨207, (0, 1), (2, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (-4536337) 67108864, #[(⟨5, 207, 0, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 207, 0, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 761, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 4, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (Nat × ReplayPermutation) := [(9, ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩), (18, ⟨#[1, 2, 0, 4, 3, 5], #[2, 0, 1, 4, 3, 5]⟩), (29, ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩), (36, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (43, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (50, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (57, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (64, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (74, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (38, ⟨#[0, 4, 1, 5, 2, 3], #[0, 2, 4, 5, 1, 3]⟩), (45, ⟨#[0, 4, 1, 5, 2, 3], #[0, 2, 4, 5, 1, 3]⟩), (67, ⟨#[0, 3, 1, 5, 4, 2], #[0, 2, 5, 1, 4, 3]⟩), (77, ⟨#[0, 3, 1, 5, 4, 2], #[0, 2, 5, 1, 4, 3]⟩), (70, ⟨#[0, 5, 3, 4, 1, 2], #[0, 4, 5, 2, 3, 1]⟩), (80, ⟨#[0, 5, 3, 4, 1, 2], #[0, 4, 5, 2, 3, 1]⟩), (84, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (88, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowWitnessOK targets pattern14 sizeOK14 2 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 3 ⟨207, (0, 1), (2, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-5777373) 67108864, #[(⟨5, 207, 0, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 207, 0, 7, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 761, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1887, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5949, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5951, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5949, 4, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (Nat × ReplayPermutation) := [(8, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (23, ⟨#[1, 4, 2, 3, 0, 5], #[4, 0, 2, 3, 1, 5]⟩), (32, ⟨#[0, 4, 2, 3, 1, 5], #[0, 4, 2, 3, 1, 5]⟩), (52, ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩), (59, ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩), (38, ⟨#[0, 4, 1, 5, 2, 3], #[0, 2, 4, 5, 1, 3]⟩), (45, ⟨#[0, 4, 1, 5, 2, 3], #[0, 2, 4, 5, 1, 3]⟩), (67, ⟨#[0, 3, 1, 5, 4, 2], #[0, 2, 5, 1, 4, 3]⟩), (77, ⟨#[0, 3, 1, 5, 4, 2], #[0, 2, 5, 1, 4, 3]⟩), (38, ⟨#[0, 4, 5, 1, 2, 3], #[0, 3, 4, 5, 1, 2]⟩), (45, ⟨#[0, 4, 5, 1, 2, 3], #[0, 3, 4, 5, 1, 2]⟩), (67, ⟨#[0, 3, 5, 1, 4, 2], #[0, 3, 5, 1, 4, 2]⟩), (77, ⟨#[0, 3, 5, 1, 4, 2], #[0, 3, 5, 1, 4, 2]⟩), (70, ⟨#[0, 5, 3, 4, 1, 2], #[0, 4, 5, 2, 3, 1]⟩), (80, ⟨#[0, 5, 3, 4, 1, 2], #[0, 4, 5, 2, 3, 1]⟩), (84, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (88, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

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

end EN.Certificate.ReplayDegreeRows.Rows01024
