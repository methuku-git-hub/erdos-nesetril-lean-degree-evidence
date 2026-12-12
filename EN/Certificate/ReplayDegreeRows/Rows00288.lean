module

public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayMin.Minimum3
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows00288

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys0 : List PatternKey := [⟨3, 7, 0, 1, #[2, 0, 1]⟩, ⟨3, 7, 0, 1, #[3, 0, 0]⟩]

theorem keysOK0 : canonicalTargetsOK (7 : ActiveMask 1) keys0 = true := by
  decide +kernel

def targetPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys0, canonicalTargetsOK_sound (7 : ActiveMask 1)
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) _ keysOK0⟩

def keys1 : List PatternKey := [⟨4, 15, 0, 1, #[1, 0, 0, 1]⟩, ⟨4, 15, 0, 1, #[1, 0, 1, 0]⟩, ⟨4, 15, 0, 1, #[2, 0, 0, 0]⟩, ⟨4, 15, 0, 3, #[0, 2, 0, 0]⟩]

theorem keysOK1 : canonicalTargetsOK (15 : ActiveMask 2) keys1 = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, canonicalTargetsOK_sound (15 : ActiveMask 2)
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) _ keysOK1⟩

def keys2 : List PatternKey := [⟨4, 31, 0, 1, #[2, 0, 0, 0]⟩, ⟨4, 31, 1, 3, #[0, 0, 2, 0]⟩]

theorem keysOK2 : canonicalTargetsOK (31 : ActiveMask 2) keys2 = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, canonicalTargetsOK_sound (31 : ActiveMask 2)
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) _ keysOK2⟩

def keys3 : List PatternKey := [⟨4, 63, 0, 1, #[2, 0, 0, 0]⟩]

theorem keysOK3 : canonicalTargetsOK (63 : ActiveMask 2) keys3 = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, canonicalTargetsOK_sound (63 : ActiveMask 2)
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) _ keysOK3⟩

def keys4 : List PatternKey := [⟨5, 31, 0, 0, #[0, 0, 0, 0, 1]⟩, ⟨5, 31, 0, 0, #[0, 0, 1, 0, 0]⟩, ⟨5, 31, 0, 0, #[0, 1, 0, 0, 0]⟩, ⟨5, 31, 0, 1, #[0, 0, 0, 0, 1]⟩, ⟨5, 31, 0, 1, #[0, 0, 1, 0, 0]⟩, ⟨5, 31, 0, 1, #[1, 0, 0, 0, 0]⟩]

theorem keysOK4 : canonicalTargetsOK (31 : ActiveMask 3) keys4 = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, canonicalTargetsOK_sound (31 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK4⟩

def keys5 : List PatternKey := [⟨5, 59, 0, 1, #[1, 0, 0, 0, 0]⟩]

theorem keysOK5 : canonicalTargetsOK (59 : ActiveMask 3) keys5 = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, canonicalTargetsOK_sound (59 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK5⟩

def keys6 : List PatternKey := [⟨5, 63, 0, 1, #[1, 0, 0, 0, 0]⟩]

theorem keysOK6 : canonicalTargetsOK (63 : ActiveMask 3) keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, canonicalTargetsOK_sound (63 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK6⟩

def keys7 : List PatternKey := [⟨5, 185, 4, 5, #[0, 1, 0, 0, 0]⟩]

theorem keysOK7 : canonicalTargetsOK (185 : ActiveMask 3) keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, canonicalTargetsOK_sound (185 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK7⟩

def keys8 : List PatternKey := [⟨5, 187, 0, 1, #[1, 0, 0, 0, 0]⟩]

theorem keysOK8 : canonicalTargetsOK (187 : ActiveMask 3) keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, canonicalTargetsOK_sound (187 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK8⟩

def keys9 : List PatternKey := [⟨5, 191, 0, 1, #[1, 0, 0, 0, 0]⟩]

theorem keysOK9 : canonicalTargetsOK (191 : ActiveMask 3) keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, canonicalTargetsOK_sound (191 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK9⟩

def keys10 : List PatternKey := [⟨5, 207, 0, 3, #[1, 0, 0, 0, 0]⟩]

theorem keysOK10 : canonicalTargetsOK (207 : ActiveMask 3) keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, canonicalTargetsOK_sound (207 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK10⟩

def keys11 : List PatternKey := [⟨5, 221, 0, 3, #[1, 0, 0, 0, 0]⟩]

theorem keysOK11 : canonicalTargetsOK (221 : ActiveMask 3) keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, canonicalTargetsOK_sound (221 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK11⟩

def keys12 : List PatternKey := [⟨5, 223, 0, 3, #[1, 0, 0, 0, 0]⟩]

theorem keysOK12 : canonicalTargetsOK (223 : ActiveMask 3) keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, canonicalTargetsOK_sound (223 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK12⟩

def keys13 : List PatternKey := [⟨5, 254, 1, 2, #[1, 0, 0, 0, 0]⟩]

theorem keysOK13 : canonicalTargetsOK (254 : ActiveMask 3) keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, canonicalTargetsOK_sound (254 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK13⟩

def keys14 : List PatternKey := [⟨5, 255, 1, 2, #[1, 0, 0, 0, 0]⟩]

theorem keysOK14 : canonicalTargetsOK (255 : ActiveMask 3) keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, canonicalTargetsOK_sound (255 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK14⟩

def keys15 : List PatternKey := [⟨6, 63, 0, 1, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK15 : canonicalTargetsOK (63 : ActiveMask 4) keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, canonicalTargetsOK_sound (63 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK15⟩

def keys16 : List PatternKey := [⟨6, 123, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 123, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 123, 1, 1, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK16 : canonicalTargetsOK (123 : ActiveMask 4) keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, canonicalTargetsOK_sound (123 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK16⟩

def keys17 : List PatternKey := [⟨6, 127, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 127, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 127, 1, 1, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK17 : canonicalTargetsOK (127 : ActiveMask 4) keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, canonicalTargetsOK_sound (127 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK17⟩

def keys18 : List PatternKey := [⟨6, 635, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 635, 0, 1, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK18 : canonicalTargetsOK (635 : ActiveMask 4) keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, canonicalTargetsOK_sound (635 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK18⟩

def keys19 : List PatternKey := [⟨6, 639, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 639, 0, 1, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK19 : canonicalTargetsOK (639 : ActiveMask 4) keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, canonicalTargetsOK_sound (639 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK19⟩

def keys20 : List PatternKey := [⟨6, 663, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 663, 1, 2, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : canonicalTargetsOK (663 : ActiveMask 4) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, canonicalTargetsOK_sound (663 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK20⟩

def keys21 : List PatternKey := [⟨6, 671, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 671, 0, 3, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : canonicalTargetsOK (671 : ActiveMask 4) keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, canonicalTargetsOK_sound (671 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK21⟩

def keys22 : List PatternKey := [⟨6, 701, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 701, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 701, 3, 3, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : canonicalTargetsOK (701 : ActiveMask 4) keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, canonicalTargetsOK_sound (701 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK22⟩

def keys23 : List PatternKey := [⟨6, 703, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 703, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 703, 2, 2, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : canonicalTargetsOK (703 : ActiveMask 4) keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, canonicalTargetsOK_sound (703 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK23⟩

def keys24 : List PatternKey := [⟨6, 766, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 766, 1, 2, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK24 : canonicalTargetsOK (766 : ActiveMask 4) keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, canonicalTargetsOK_sound (766 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK24⟩

def keys25 : List PatternKey := [⟨6, 767, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 767, 1, 2, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK25 : canonicalTargetsOK (767 : ActiveMask 4) keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, canonicalTargetsOK_sound (767 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK25⟩

def keys26 : List PatternKey := [⟨6, 926, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 926, 1, 2, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK26 : canonicalTargetsOK (926 : ActiveMask 4) keys26 = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, canonicalTargetsOK_sound (926 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK26⟩

def keys27 : List PatternKey := [⟨6, 927, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 927, 1, 2, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK27 : canonicalTargetsOK (927 : ActiveMask 4) keys27 = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, canonicalTargetsOK_sound (927 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK27⟩

def keys28 : List PatternKey := [⟨6, 958, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 958, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 958, 2, 2, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK28 : canonicalTargetsOK (958 : ActiveMask 4) keys28 = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, canonicalTargetsOK_sound (958 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK28⟩

def keys29 : List PatternKey := [⟨6, 959, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 959, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 959, 2, 2, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK29 : canonicalTargetsOK (959 : ActiveMask 4) keys29 = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, canonicalTargetsOK_sound (959 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK29⟩

def keys30 : List PatternKey := [⟨6, 1022, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1022, 1, 2, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK30 : canonicalTargetsOK (1022 : ActiveMask 4) keys30 = true := by
  decide +kernel

def targetPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys30, canonicalTargetsOK_sound (1022 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK30⟩

def keys31 : List PatternKey := [⟨6, 1023, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1023, 1, 2, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK31 : canonicalTargetsOK (1023 : ActiveMask 4) keys31 = true := by
  decide +kernel

def targetPart31 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys31, canonicalTargetsOK_sound (1023 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK31⟩

def targetParts : List {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  [targetPart0, targetPart1, targetPart2, targetPart3, targetPart4, targetPart5, targetPart6, targetPart7, targetPart8, targetPart9, targetPart10, targetPart11, targetPart12, targetPart13, targetPart14, targetPart15, targetPart16, targetPart17, targetPart18, targetPart19, targetPart20, targetPart21, targetPart22, targetPart23, targetPart24, targetPart25, targetPart26, targetPart27, targetPart28, targetPart29, targetPart30, targetPart31]

def targets : Array PatternKey := (targetParts.flatMap Subtype.val).toArray

theorem targetsValid : ∀ k ∈ targets.toList, ∃ K, serialize K = k := by
  intro k hk
  simp only [targets, List.toList_toArray, List.mem_flatMap] at hk
  obtain ⟨part, _, hk⟩ := hk
  exact part.property k hk

def pattern0 : Pattern :=
  replayPatternAt 3 ⟨31, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-1536337) 33554432, #[(⟨5, 31, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 123, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 639, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 703, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 766, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 767, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 958, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (Nat × ReplayPermutation) := [(11, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (26, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (29, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (32, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (34, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (40, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (43, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (46, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (48, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (40, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (43, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (46, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (48, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (54, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (57, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (60, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (62, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨31, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (537155) 16777216, #[(⟨5, 31, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 0, 0, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 123, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 639, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 703, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 766, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 767, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 958, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (Nat × ReplayPermutation) := [(10, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (28, ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩), (31, ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩), (32, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (34, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (42, ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩), (45, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (46, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (48, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (42, ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩), (45, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (46, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (48, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (56, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (59, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (60, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (62, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨31, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (1600461) 67108864, #[(⟨5, 31, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 663, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (Nat × ReplayPermutation) := [(9, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (36, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (38, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (40, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (43, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (42, ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩), (45, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (46, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (48, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (50, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (52, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (54, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (57, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (56, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (59, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (60, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (62, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨31, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (1600461) 67108864, #[(⟨5, 31, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 663, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (Nat × ReplayPermutation) := [(9, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (36, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (38, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (40, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (43, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (42, ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩), (45, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (46, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (48, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (50, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (52, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (54, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (57, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (56, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (59, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (60, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (62, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 1 ⟨7, (0, 1), (0, 2), #[2, 0, 0]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-2493457) 33554432, #[(⟨3, 7, 0, 1, #[2, 0, 0]⟩, 1), (⟨3, 7, 0, 1, #[3, 0, 0]⟩, -1), (⟨4, 15, 0, 1, #[2, 0, 0, 0]⟩, -1), (⟨4, 31, 0, 1, #[2, 0, 0, 0]⟩, -2), (⟨4, 63, 0, 1, #[2, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (Nat × ReplayPermutation) := [(1, ⟨#[0, 1, 2], #[0, 1, 2]⟩), (4, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (6, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (6, ⟨#[0, 2, 1, 3], #[0, 2, 1, 3]⟩), (8, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩)]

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
  replayPatternAt 1 ⟨7, (0, 1), (0, 2), #[2, 0, 0]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-4083347) 67108864, #[(⟨3, 7, 0, 1, #[2, 0, 0]⟩, 1), (⟨3, 7, 0, 1, #[2, 0, 1]⟩, -1), (⟨4, 15, 0, 3, #[0, 2, 0, 0]⟩, -1), (⟨4, 31, 0, 1, #[2, 0, 0, 0]⟩, -1), (⟨4, 31, 1, 3, #[0, 0, 2, 0]⟩, -1), (⟨4, 63, 0, 1, #[2, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (Nat × ReplayPermutation) := [(0, ⟨#[0, 2, 1], #[0, 2, 1]⟩), (5, ⟨#[1, 0, 2, 3], #[1, 0, 2, 3]⟩), (6, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (7, ⟨#[2, 0, 1, 3], #[1, 2, 0, 3]⟩), (8, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩)]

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
  replayPatternAt 1 ⟨7, (0, 1), (0, 2), #[2, 0, 0]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-4083347) 67108864, #[(⟨3, 7, 0, 1, #[2, 0, 0]⟩, 1), (⟨3, 7, 0, 1, #[2, 0, 1]⟩, -1), (⟨4, 15, 0, 3, #[0, 2, 0, 0]⟩, -1), (⟨4, 31, 0, 1, #[2, 0, 0, 0]⟩, -1), (⟨4, 31, 1, 3, #[0, 0, 2, 0]⟩, -1), (⟨4, 63, 0, 1, #[2, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (Nat × ReplayPermutation) := [(0, ⟨#[0, 2, 1], #[0, 2, 1]⟩), (5, ⟨#[1, 0, 2, 3], #[1, 0, 2, 3]⟩), (6, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (7, ⟨#[2, 0, 1, 3], #[1, 2, 0, 3]⟩), (8, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨15, (0, 1), (0, 2), #[1, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (393225) 33554432, #[(⟨4, 15, 0, 1, #[1, 0, 0, 0]⟩, 1), (⟨4, 15, 0, 1, #[2, 0, 0, 0]⟩, -1), (⟨5, 31, 0, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 1, #[1, 0, 0, 0, 0]⟩, -2), (⟨5, 191, 0, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 3, #[1, 0, 0, 0, 0]⟩, -2), (⟨5, 255, 1, 2, #[1, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (Nat × ReplayPermutation) := [(4, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (14, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (16, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (16, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (19, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (20, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩), (22, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (22, ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩), (24, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowWitnessOK targets pattern7 sizeOK7 0 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (0, 2), #[1, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (364989) 67108864, #[(⟨4, 15, 0, 1, #[1, 0, 0, 0]⟩, 1), (⟨4, 15, 0, 1, #[1, 0, 1, 0]⟩, -1), (⟨5, 59, 0, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 191, 0, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 2, #[1, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (Nat × ReplayPermutation) := [(3, ⟨#[0, 2, 1, 3], #[0, 2, 1, 3]⟩), (15, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (16, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (18, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (19, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (21, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (22, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (23, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (24, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowWitnessOK targets pattern8 sizeOK8 1 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (0, 2), #[1, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (364989) 67108864, #[(⟨4, 15, 0, 1, #[1, 0, 0, 0]⟩, 1), (⟨4, 15, 0, 1, #[1, 0, 1, 0]⟩, -1), (⟨5, 59, 0, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 191, 0, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 2, #[1, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (Nat × ReplayPermutation) := [(3, ⟨#[0, 2, 1, 3], #[0, 2, 1, 3]⟩), (15, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (16, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (18, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (19, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (21, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (22, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (23, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (24, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowWitnessOK targets pattern9 sizeOK9 1 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (0, 2), #[1, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-1180853) 33554432, #[(⟨4, 15, 0, 1, #[1, 0, 0, 0]⟩, 1), (⟨4, 15, 0, 1, #[1, 0, 0, 1]⟩, -1), (⟨5, 185, 4, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 3, #[1, 0, 0, 0, 0]⟩, -2), (⟨5, 223, 0, 3, #[1, 0, 0, 0, 0]⟩, -2), (⟨5, 254, 1, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 2, #[1, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (Nat × ReplayPermutation) := [(2, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (17, ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩), (20, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩), (21, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (22, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (21, ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩), (22, ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩), (23, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (24, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowWitnessOK targets pattern10 sizeOK10 3 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 3 ⟨31, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-9626123) 33554432, #[(⟨5, 31, 0, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 0, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 63, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 639, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 703, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -4), (⟨6, 767, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 927, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1023, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (Nat × ReplayPermutation) := [(14, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (25, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (30, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (30, ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩), (35, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (39, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (44, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (44, ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩), (49, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (39, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (44, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (44, ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩), (49, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (53, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (58, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (58, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (63, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨31, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (11495) 524288, #[(⟨5, 31, 0, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 123, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 639, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 703, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 766, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 767, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 958, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (Nat × ReplayPermutation) := [(13, ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩), (27, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (30, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (33, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (35, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (41, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (44, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (47, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (49, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (41, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (44, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (47, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (49, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (55, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (58, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (61, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (63, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨31, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (11495) 524288, #[(⟨5, 31, 0, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 123, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 639, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 703, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 766, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 767, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 958, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (Nat × ReplayPermutation) := [(13, ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩), (27, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (30, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (33, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (35, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (41, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (44, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (47, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (49, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (41, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (44, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (47, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (49, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (55, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (58, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (61, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (63, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowWitnessOK targets pattern13 sizeOK13 1 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 3 ⟨31, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (-81063) 4194304, #[(⟨5, 31, 0, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 0, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 663, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 703, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 766, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 959, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1022, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (Nat × ReplayPermutation) := [(12, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (37, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (39, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (41, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (44, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (41, ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩), (44, ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩), (47, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (49, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (51, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (53, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (55, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (58, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (55, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (58, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (61, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (63, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨31, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-81063) 4194304, #[(⟨5, 31, 0, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 0, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 663, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 703, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 766, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 959, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1022, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (Nat × ReplayPermutation) := [(12, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (37, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (39, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (41, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (44, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (41, ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩), (44, ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩), (47, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (49, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (51, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (53, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (55, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (58, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (55, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (58, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (61, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (63, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowWitnessOK targets pattern15 sizeOK15 3 witnesses15 row15 = true := by
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 3 row15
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

end EN.Certificate.ReplayDegreeRows.Rows00288
