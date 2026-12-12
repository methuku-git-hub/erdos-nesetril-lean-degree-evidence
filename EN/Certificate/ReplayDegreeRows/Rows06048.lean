module

public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayIndexedTargets
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows06048

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys0 : List PatternKey := [⟨5, 221, 3, 7, #[0, 1, 0, 0, 1]⟩, ⟨5, 221, 3, 7, #[0, 1, 1, 0, 0]⟩, ⟨5, 221, 7, 7, #[0, 1, 0, 0, 1]⟩, ⟨5, 221, 7, 7, #[0, 1, 0, 1, 0]⟩, ⟨5, 221, 7, 7, #[0, 1, 1, 0, 0]⟩, ⟨5, 221, 7, 7, #[0, 2, 0, 0, 0]⟩, ⟨5, 221, 7, 7, #[1, 1, 0, 0, 0]⟩]

theorem keysOK0 : canonicalTargetsOK (221 : ActiveMask 3) keys0 = true := by
  decide +kernel

def targetPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys0, canonicalTargetsOK_sound (221 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK0⟩

def keys1 : List PatternKey := [⟨6, 701, 7, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 701, 7, 9, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 701, 7, 9, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 701, 7, 9, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 701, 7, 9, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 701, 7, 9, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 701, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 701, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 701, 9, 9, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK1 : canonicalTargetsOK (701 : ActiveMask 4) keys1 = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, canonicalTargetsOK_sound (701 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK1⟩

def keys2 : List PatternKey := [⟨6, 762, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 762, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 762, 3, 6, #[0, 0, 1, 0, 0, 0]⟩]

theorem keysOK2 : canonicalTargetsOK (762 : ActiveMask 4) keys2 = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, canonicalTargetsOK_sound (762 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK2⟩

def keys3 : List PatternKey := [⟨6, 957, 9, 9, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK3 : canonicalTargetsOK (957 : ActiveMask 4) keys3 = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, canonicalTargetsOK_sound (957 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK3⟩

def keys4 : List PatternKey := [⟨6, 958, 2, 7, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 958, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 958, 7, 7, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK4 : canonicalTargetsOK (958 : ActiveMask 4) keys4 = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, canonicalTargetsOK_sound (958 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK4⟩

def keys5 : List PatternKey := [⟨6, 1749, 0, 10, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 1749, 10, 10, #[0, 0, 0, 1, 0, 0]⟩]

theorem keysOK5 : canonicalTargetsOK (1749 : ActiveMask 4) keys5 = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, canonicalTargetsOK_sound (1749 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK5⟩

def keys6 : List PatternKey := [⟨6, 1883, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 1883, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 1883, 6, 10, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK6 : canonicalTargetsOK (1883 : ActiveMask 4) keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, canonicalTargetsOK_sound (1883 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK6⟩

def keys7 : List PatternKey := [⟨6, 1885, 0, 10, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 1885, 6, 10, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 1885, 10, 10, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 1885, 10, 10, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK7 : canonicalTargetsOK (1885 : ActiveMask 4) keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, canonicalTargetsOK_sound (1885 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK7⟩

def keys8 : List PatternKey := [⟨6, 1916, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 1916, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 1916, 3, 5, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 1916, 3, 6, #[0, 0, 1, 0, 0, 0]⟩]

theorem keysOK8 : canonicalTargetsOK (1916 : ActiveMask 4) keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, canonicalTargetsOK_sound (1916 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK8⟩

def keys9 : List PatternKey := [⟨6, 1917, 4, 10, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 1917, 10, 10, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 1917, 10, 10, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK9 : canonicalTargetsOK (1917 : ActiveMask 4) keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, canonicalTargetsOK_sound (1917 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK9⟩

def keys10 : List PatternKey := [⟨6, 2014, 1, 8, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 2014, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 2014, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 2014, 8, 9, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK10 : canonicalTargetsOK (2014 : ActiveMask 4) keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, canonicalTargetsOK_sound (2014 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK10⟩

def keys11 : List PatternKey := [⟨6, 5941, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 5941, 0, 10, #[0, 0, 0, 1, 0, 0]⟩]

theorem keysOK11 : canonicalTargetsOK (5941 : ActiveMask 4) keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, canonicalTargetsOK_sound (5941 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK11⟩

def keys12 : List PatternKey := [⟨6, 5949, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 5949, 8, 9, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5949, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 5949, 9, 9, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK12 : canonicalTargetsOK (5949 : ActiveMask 4) keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, canonicalTargetsOK_sound (5949 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK12⟩

def keys13 : List PatternKey := [⟨6, 5950, 2, 8, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 5950, 8, 8, #[0, 0, 1, 0, 0, 0]⟩]

theorem keysOK13 : canonicalTargetsOK (5950 : ActiveMask 4) keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, canonicalTargetsOK_sound (5950 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK13⟩

def keys14 : List PatternKey := [⟨6, 6010, 3, 8, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6010, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6010, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6010, 4, 9, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK14 : canonicalTargetsOK (6010 : ActiveMask 4) keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, canonicalTargetsOK_sound (6010 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK14⟩

def keys15 : List PatternKey := [⟨6, 6011, 4, 12, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6011, 12, 12, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK15 : canonicalTargetsOK (6011 : ActiveMask 4) keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, canonicalTargetsOK_sound (6011 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK15⟩

def keys16 : List PatternKey := [⟨6, 6014, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6014, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6014, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6014, 8, 10, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK16 : canonicalTargetsOK (6014 : ActiveMask 4) keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, canonicalTargetsOK_sound (6014 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK16⟩

def keys17 : List PatternKey := [⟨6, 7100, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7100, 2, 5, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK17 : canonicalTargetsOK (7100 : ActiveMask 4) keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, canonicalTargetsOK_sound (7100 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK17⟩

def keys18 : List PatternKey := [⟨6, 7101, 3, 11, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7101, 11, 11, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7101, 11, 11, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7101, 11, 12, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK18 : canonicalTargetsOK (7101 : ActiveMask 4) keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, canonicalTargetsOK_sound (7101 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK18⟩

def keys19 : List PatternKey := [⟨6, 7103, 8, 12, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 7103, 12, 12, #[0, 0, 1, 0, 0, 0]⟩]

theorem keysOK19 : canonicalTargetsOK (7103 : ActiveMask 4) keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, canonicalTargetsOK_sound (7103 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK19⟩

def keys20 : List PatternKey := [⟨7, 2429, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2429, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : indexedTargetsOK_seven (2429 : ActiveMask 5) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, indexedTargetsOK_seven_sound (2429 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK20⟩

def keys21 : List PatternKey := [⟨7, 2925, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2925, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : indexedTargetsOK_seven (2925 : ActiveMask 5) keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, indexedTargetsOK_seven_sound (2925 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK21⟩

def keys22 : List PatternKey := [⟨7, 2926, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2926, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : indexedTargetsOK_seven (2926 : ActiveMask 5) keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, indexedTargetsOK_seven_sound (2926 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK22⟩

def keys23 : List PatternKey := [⟨7, 2941, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2941, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : indexedTargetsOK_seven (2941 : ActiveMask 5) keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, indexedTargetsOK_seven_sound (2941 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK23⟩

def keys24 : List PatternKey := [⟨7, 2942, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2942, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK24 : indexedTargetsOK_seven (2942 : ActiveMask 5) keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, indexedTargetsOK_seven_sound (2942 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK24⟩

def keys25 : List PatternKey := [⟨7, 6827, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK25 : indexedTargetsOK_seven (6827 : ActiveMask 5) keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, indexedTargetsOK_seven_sound (6827 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK25⟩

def keys26 : List PatternKey := [⟨7, 6829, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK26 : indexedTargetsOK_seven (6829 : ActiveMask 5) keys26 = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, indexedTargetsOK_seven_sound (6829 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK26⟩

def keys27 : List PatternKey := [⟨7, 6843, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6843, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK27 : indexedTargetsOK_seven (6843 : ActiveMask 5) keys27 = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, indexedTargetsOK_seven_sound (6843 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK27⟩

def keys28 : List PatternKey := [⟨7, 6845, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6845, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK28 : indexedTargetsOK_seven (6845 : ActiveMask 5) keys28 = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, indexedTargetsOK_seven_sound (6845 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK28⟩

def keys29 : List PatternKey := [⟨7, 6905, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6905, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK29 : indexedTargetsOK_seven (6905 : ActiveMask 5) keys29 = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, indexedTargetsOK_seven_sound (6905 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK29⟩

def keys30 : List PatternKey := [⟨7, 6909, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6909, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK30 : indexedTargetsOK_seven (6909 : ActiveMask 5) keys30 = true := by
  decide +kernel

def targetPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys30, indexedTargetsOK_seven_sound (6909 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK30⟩

def keys31 : List PatternKey := [⟨7, 7091, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7091, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK31 : indexedTargetsOK_seven (7091 : ActiveMask 5) keys31 = true := by
  decide +kernel

def targetPart31 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys31, indexedTargetsOK_seven_sound (7091 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK31⟩

def keys32 : List PatternKey := [⟨7, 7094, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7094, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK32 : indexedTargetsOK_seven (7094 : ActiveMask 5) keys32 = true := by
  decide +kernel

def targetPart32 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys32, indexedTargetsOK_seven_sound (7094 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK32⟩

def keys33 : List PatternKey := [⟨7, 7095, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7095, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK33 : indexedTargetsOK_seven (7095 : ActiveMask 5) keys33 = true := by
  decide +kernel

def targetPart33 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys33, indexedTargetsOK_seven_sound (7095 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK33⟩

def keys34 : List PatternKey := [⟨7, 7102, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7102, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK34 : indexedTargetsOK_seven (7102 : ActiveMask 5) keys34 = true := by
  decide +kernel

def targetPart34 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys34, indexedTargetsOK_seven_sound (7102 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK34⟩

def keys35 : List PatternKey := [⟨7, 39541, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39541, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK35 : indexedTargetsOK_seven (39541 : ActiveMask 5) keys35 = true := by
  decide +kernel

def targetPart35 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys35, indexedTargetsOK_seven_sound (39541 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK35⟩

def keys36 : List PatternKey := [⟨7, 39542, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39542, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK36 : indexedTargetsOK_seven (39542 : ActiveMask 5) keys36 = true := by
  decide +kernel

def targetPart36 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys36, indexedTargetsOK_seven_sound (39542 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK36⟩

def keys37 : List PatternKey := [⟨7, 39549, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39549, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK37 : indexedTargetsOK_seven (39549 : ActiveMask 5) keys37 = true := by
  decide +kernel

def targetPart37 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys37, indexedTargetsOK_seven_sound (39549 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK37⟩

def keys38 : List PatternKey := [⟨7, 39550, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39550, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK38 : indexedTargetsOK_seven (39550 : ActiveMask 5) keys38 = true := by
  decide +kernel

def targetPart38 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys38, indexedTargetsOK_seven_sound (39550 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK38⟩

def keys39 : List PatternKey := [⟨7, 39673, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39673, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK39 : indexedTargetsOK_seven (39673 : ActiveMask 5) keys39 = true := by
  decide +kernel

def targetPart39 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys39, indexedTargetsOK_seven_sound (39673 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK39⟩

def keys40 : List PatternKey := [⟨7, 39674, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39674, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK40 : indexedTargetsOK_seven (39674 : ActiveMask 5) keys40 = true := by
  decide +kernel

def targetPart40 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys40, indexedTargetsOK_seven_sound (39674 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK40⟩

def keys41 : List PatternKey := [⟨7, 39675, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39675, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK41 : indexedTargetsOK_seven (39675 : ActiveMask 5) keys41 = true := by
  decide +kernel

def targetPart41 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys41, indexedTargetsOK_seven_sound (39675 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK41⟩

def keys42 : List PatternKey := [⟨7, 39678, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39678, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK42 : indexedTargetsOK_seven (39678 : ActiveMask 5) keys42 = true := by
  decide +kernel

def targetPart42 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys42, indexedTargetsOK_seven_sound (39678 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK42⟩

def keys43 : List PatternKey := [⟨7, 42101, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK43 : indexedTargetsOK_seven (42101 : ActiveMask 5) keys43 = true := by
  decide +kernel

def targetPart43 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys43, indexedTargetsOK_seven_sound (42101 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK43⟩

def keys44 : List PatternKey := [⟨7, 42109, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42109, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK44 : indexedTargetsOK_seven (42109 : ActiveMask 5) keys44 = true := by
  decide +kernel

def targetPart44 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys44, indexedTargetsOK_seven_sound (42109 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK44⟩

def keys45 : List PatternKey := [⟨7, 42233, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42233, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK45 : indexedTargetsOK_seven (42233 : ActiveMask 5) keys45 = true := by
  decide +kernel

def targetPart45 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys45, indexedTargetsOK_seven_sound (42233 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK45⟩

def keys46 : List PatternKey := [⟨7, 42234, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42234, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK46 : indexedTargetsOK_seven (42234 : ActiveMask 5) keys46 = true := by
  decide +kernel

def targetPart46 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys46, indexedTargetsOK_seven_sound (42234 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK46⟩

def keys47 : List PatternKey := [⟨7, 42235, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42235, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK47 : indexedTargetsOK_seven (42235 : ActiveMask 5) keys47 = true := by
  decide +kernel

def targetPart47 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys47, indexedTargetsOK_seven_sound (42235 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK47⟩

def keys48 : List PatternKey := [⟨7, 42238, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42238, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK48 : indexedTargetsOK_seven (42238 : ActiveMask 5) keys48 = true := by
  decide +kernel

def targetPart48 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys48, indexedTargetsOK_seven_sound (42238 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK48⟩

def keys49 : List PatternKey := [⟨7, 43815, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK49 : indexedTargetsOK_seven (43815 : ActiveMask 5) keys49 = true := by
  decide +kernel

def targetPart49 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys49, indexedTargetsOK_seven_sound (43815 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK49⟩

def keys50 : List PatternKey := [⟨7, 43823, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43823, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK50 : indexedTargetsOK_seven (43823 : ActiveMask 5) keys50 = true := by
  decide +kernel

def targetPart50 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys50, indexedTargetsOK_seven_sound (43823 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK50⟩

def keys51 : List PatternKey := [⟨7, 43893, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43893, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK51 : indexedTargetsOK_seven (43893 : ActiveMask 5) keys51 = true := by
  decide +kernel

def targetPart51 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys51, indexedTargetsOK_seven_sound (43893 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK51⟩

def keys52 : List PatternKey := [⟨7, 43895, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43895, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK52 : indexedTargetsOK_seven (43895 : ActiveMask 5) keys52 = true := by
  decide +kernel

def targetPart52 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys52, indexedTargetsOK_seven_sound (43895 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK52⟩

def keys53 : List PatternKey := [⟨7, 43900, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43900, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK53 : indexedTargetsOK_seven (43900 : ActiveMask 5) keys53 = true := by
  decide +kernel

def targetPart53 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys53, indexedTargetsOK_seven_sound (43900 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK53⟩

def keys54 : List PatternKey := [⟨7, 43901, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43901, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK54 : indexedTargetsOK_seven (43901 : ActiveMask 5) keys54 = true := by
  decide +kernel

def targetPart54 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys54, indexedTargetsOK_seven_sound (43901 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK54⟩

def keys55 : List PatternKey := [⟨7, 44026, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44026, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK55 : indexedTargetsOK_seven (44026 : ActiveMask 5) keys55 = true := by
  decide +kernel

def targetPart55 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys55, indexedTargetsOK_seven_sound (44026 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK55⟩

def keys56 : List PatternKey := [⟨7, 44027, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44027, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK56 : indexedTargetsOK_seven (44027 : ActiveMask 5) keys56 = true := by
  decide +kernel

def targetPart56 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys56, indexedTargetsOK_seven_sound (44027 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK56⟩

def keys57 : List PatternKey := [⟨7, 44281, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44281, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK57 : indexedTargetsOK_seven (44281 : ActiveMask 5) keys57 = true := by
  decide +kernel

def targetPart57 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys57, indexedTargetsOK_seven_sound (44281 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK57⟩

def keys58 : List PatternKey := [⟨7, 44283, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44283, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK58 : indexedTargetsOK_seven (44283 : ActiveMask 5) keys58 = true := by
  decide +kernel

def targetPart58 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys58, indexedTargetsOK_seven_sound (44283 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK58⟩

def keys59 : List PatternKey := [⟨7, 44341, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK59 : indexedTargetsOK_seven (44341 : ActiveMask 5) keys59 = true := by
  decide +kernel

def targetPart59 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys59, indexedTargetsOK_seven_sound (44341 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK59⟩

def keys60 : List PatternKey := [⟨7, 44343, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44343, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK60 : indexedTargetsOK_seven (44343 : ActiveMask 5) keys60 = true := by
  decide +kernel

def targetPart60 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys60, indexedTargetsOK_seven_sound (44343 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK60⟩

def keys61 : List PatternKey := [⟨7, 44348, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK61 : indexedTargetsOK_seven (44348 : ActiveMask 5) keys61 = true := by
  decide +kernel

def targetPart61 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys61, indexedTargetsOK_seven_sound (44348 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK61⟩

def keys62 : List PatternKey := [⟨7, 44349, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44349, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK62 : indexedTargetsOK_seven (44349 : ActiveMask 5) keys62 = true := by
  decide +kernel

def targetPart62 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys62, indexedTargetsOK_seven_sound (44349 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK62⟩

def keys63 : List PatternKey := [⟨7, 44405, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44405, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK63 : indexedTargetsOK_seven (44405 : ActiveMask 5) keys63 = true := by
  decide +kernel

def targetPart63 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys63, indexedTargetsOK_seven_sound (44405 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK63⟩

def keys64 : List PatternKey := [⟨7, 44407, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44407, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK64 : indexedTargetsOK_seven (44407 : ActiveMask 5) keys64 = true := by
  decide +kernel

def targetPart64 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys64, indexedTargetsOK_seven_sound (44407 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK64⟩

def keys65 : List PatternKey := [⟨7, 44412, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44412, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK65 : indexedTargetsOK_seven (44412 : ActiveMask 5) keys65 = true := by
  decide +kernel

def targetPart65 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys65, indexedTargetsOK_seven_sound (44412 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK65⟩

def keys66 : List PatternKey := [⟨7, 44413, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44413, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK66 : indexedTargetsOK_seven (44413 : ActiveMask 5) keys66 = true := by
  decide +kernel

def targetPart66 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys66, indexedTargetsOK_seven_sound (44413 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK66⟩

def keys67 : List PatternKey := [⟨7, 44474, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44474, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK67 : indexedTargetsOK_seven (44474 : ActiveMask 5) keys67 = true := by
  decide +kernel

def targetPart67 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys67, indexedTargetsOK_seven_sound (44474 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK67⟩

def keys68 : List PatternKey := [⟨7, 44475, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44475, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK68 : indexedTargetsOK_seven (44475 : ActiveMask 5) keys68 = true := by
  decide +kernel

def targetPart68 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys68, indexedTargetsOK_seven_sound (44475 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK68⟩

def keys69 : List PatternKey := [⟨7, 44476, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44476, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK69 : indexedTargetsOK_seven (44476 : ActiveMask 5) keys69 = true := by
  decide +kernel

def targetPart69 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys69, indexedTargetsOK_seven_sound (44476 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK69⟩

def keys70 : List PatternKey := [⟨7, 44477, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44477, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK70 : indexedTargetsOK_seven (44477 : ActiveMask 5) keys70 = true := by
  decide +kernel

def targetPart70 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys70, indexedTargetsOK_seven_sound (44477 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK70⟩

def keys71 : List PatternKey := [⟨7, 44538, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44538, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK71 : indexedTargetsOK_seven (44538 : ActiveMask 5) keys71 = true := by
  decide +kernel

def targetPart71 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys71, indexedTargetsOK_seven_sound (44538 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK71⟩

def keys72 : List PatternKey := [⟨7, 44539, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44539, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK72 : indexedTargetsOK_seven (44539 : ActiveMask 5) keys72 = true := by
  decide +kernel

def targetPart72 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys72, indexedTargetsOK_seven_sound (44539 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK72⟩

def keys73 : List PatternKey := [⟨7, 44540, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44540, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK73 : indexedTargetsOK_seven (44540 : ActiveMask 5) keys73 = true := by
  decide +kernel

def targetPart73 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys73, indexedTargetsOK_seven_sound (44540 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK73⟩

def keys74 : List PatternKey := [⟨7, 44541, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44541, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK74 : indexedTargetsOK_seven (44541 : ActiveMask 5) keys74 = true := by
  decide +kernel

def targetPart74 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys74, indexedTargetsOK_seven_sound (44541 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK74⟩

def keys75 : List PatternKey := [⟨7, 44858, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK75 : indexedTargetsOK_seven (44858 : ActiveMask 5) keys75 = true := by
  decide +kernel

def targetPart75 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys75, indexedTargetsOK_seven_sound (44858 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK75⟩

def keys76 : List PatternKey := [⟨7, 44859, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44859, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK76 : indexedTargetsOK_seven (44859 : ActiveMask 5) keys76 = true := by
  decide +kernel

def targetPart76 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys76, indexedTargetsOK_seven_sound (44859 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK76⟩

def keys77 : List PatternKey := [⟨7, 44922, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44922, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK77 : indexedTargetsOK_seven (44922 : ActiveMask 5) keys77 = true := by
  decide +kernel

def targetPart77 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys77, indexedTargetsOK_seven_sound (44922 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK77⟩

def keys78 : List PatternKey := [⟨7, 44923, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44923, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK78 : indexedTargetsOK_seven (44923 : ActiveMask 5) keys78 = true := by
  decide +kernel

def targetPart78 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys78, indexedTargetsOK_seven_sound (44923 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK78⟩

def keys79 : List PatternKey := [⟨7, 44924, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44924, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK79 : indexedTargetsOK_seven (44924 : ActiveMask 5) keys79 = true := by
  decide +kernel

def targetPart79 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys79, indexedTargetsOK_seven_sound (44924 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK79⟩

def keys80 : List PatternKey := [⟨7, 44925, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44925, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK80 : indexedTargetsOK_seven (44925 : ActiveMask 5) keys80 = true := by
  decide +kernel

def targetPart80 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys80, indexedTargetsOK_seven_sound (44925 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK80⟩

def keys81 : List PatternKey := [⟨7, 44926, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44926, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK81 : indexedTargetsOK_seven (44926 : ActiveMask 5) keys81 = true := by
  decide +kernel

def targetPart81 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys81, indexedTargetsOK_seven_sound (44926 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK81⟩

def keys82 : List PatternKey := [⟨7, 44927, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44927, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK82 : indexedTargetsOK_seven (44927 : ActiveMask 5) keys82 = true := by
  decide +kernel

def targetPart82 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys82, indexedTargetsOK_seven_sound (44927 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK82⟩

def targetParts : List {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  [targetPart0, targetPart1, targetPart2, targetPart3, targetPart4, targetPart5, targetPart6, targetPart7, targetPart8, targetPart9, targetPart10, targetPart11, targetPart12, targetPart13, targetPart14, targetPart15, targetPart16, targetPart17, targetPart18, targetPart19, targetPart20, targetPart21, targetPart22, targetPart23, targetPart24, targetPart25, targetPart26, targetPart27, targetPart28, targetPart29, targetPart30, targetPart31, targetPart32, targetPart33, targetPart34, targetPart35, targetPart36, targetPart37, targetPart38, targetPart39, targetPart40, targetPart41, targetPart42, targetPart43, targetPart44, targetPart45, targetPart46, targetPart47, targetPart48, targetPart49, targetPart50, targetPart51, targetPart52, targetPart53, targetPart54, targetPart55, targetPart56, targetPart57, targetPart58, targetPart59, targetPart60, targetPart61, targetPart62, targetPart63, targetPart64, targetPart65, targetPart66, targetPart67, targetPart68, targetPart69, targetPart70, targetPart71, targetPart72, targetPart73, targetPart74, targetPart75, targetPart76, targetPart77, targetPart78, targetPart79, targetPart80, targetPart81, targetPart82]

def targets : Array PatternKey := (targetParts.flatMap Subtype.val).toArray

theorem targetsValid : ∀ k ∈ targets.toList, ∃ K, serialize K = k := by
  intro k hk
  simp only [targets, List.toList_toArray, List.mem_flatMap] at hk
  obtain ⟨part, _, hk⟩ := hk
  exact part.property k hk

def pattern0 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 4), (2, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (294271) 67108864, #[(⟨5, 221, 3, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 221, 3, 7, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 762, 3, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 8, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 3, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7100, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 11, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 11, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 8, 12, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (Nat × ReplayPermutation) := [(1, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (18, ⟨#[1, 2, 0, 4, 3, 5], #[2, 0, 1, 4, 3, 5]⟩), (20, ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩), (27, ⟨#[2, 0, 1, 3, 4, 5], #[1, 2, 0, 3, 4, 5]⟩), (36, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (44, ⟨#[2, 3, 0, 1, 4, 5], #[2, 3, 0, 1, 4, 5]⟩), (45, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (46, ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩), (55, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (34, ⟨#[2, 3, 0, 4, 1, 5], #[2, 4, 0, 1, 3, 5]⟩), (39, ⟨#[0, 4, 1, 5, 2, 3], #[0, 2, 4, 5, 1, 3]⟩), (51, ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩), (57, ⟨#[0, 3, 1, 5, 4, 2], #[0, 2, 5, 1, 4, 3]⟩), (62, ⟨#[2, 5, 0, 3, 1, 4], #[2, 4, 0, 3, 5, 1]⟩), (63, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (66, ⟨#[2, 1, 4, 3, 5, 0], #[5, 1, 0, 3, 2, 4]⟩), (67, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨221, (0, 4), (2, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-695115) 16777216, #[(⟨5, 221, 3, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 221, 3, 7, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 1749, 0, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 6, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5950, 2, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 8, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 8, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 3, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7100, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 11, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 11, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 8, 12, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (Nat × ReplayPermutation) := [(0, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (23, ⟨#[1, 3, 2, 4, 0, 5], #[4, 0, 2, 1, 3, 5]⟩), (28, ⟨#[0, 3, 2, 4, 1, 5], #[0, 4, 2, 1, 3, 5]⟩), (29, ⟨#[3, 0, 4, 2, 1, 5], #[1, 4, 3, 0, 2, 5]⟩), (49, ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩), (34, ⟨#[2, 3, 0, 4, 1, 5], #[2, 4, 0, 1, 3, 5]⟩), (39, ⟨#[0, 4, 1, 5, 2, 3], #[0, 2, 4, 5, 1, 3]⟩), (51, ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩), (57, ⟨#[0, 3, 1, 5, 4, 2], #[0, 2, 5, 1, 4, 3]⟩), (35, ⟨#[3, 2, 4, 0, 1, 5], #[3, 4, 1, 0, 2, 5]⟩), (54, ⟨#[2, 1, 5, 0, 3, 4], #[3, 1, 0, 4, 5, 2]⟩), (42, ⟨#[3, 0, 5, 1, 2, 4], #[1, 3, 4, 0, 5, 2]⟩), (60, ⟨#[2, 0, 5, 1, 4, 3], #[1, 3, 0, 5, 4, 2]⟩), (62, ⟨#[2, 5, 0, 3, 1, 4], #[2, 4, 0, 3, 5, 1]⟩), (63, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (66, ⟨#[2, 1, 4, 3, 5, 0], #[5, 1, 0, 3, 2, 4]⟩), (67, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowWitnessOK targets pattern1 sizeOK1 4 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 4 ⟨701, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-125009) 67108864, #[(⟨6, 701, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 7, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (Nat × ReplayPermutation) := [(12, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (69, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩), (75, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩), (78, ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩), (87, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (82, ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩), (93, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (101, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (109, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (83, ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩), (104, ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩), (96, ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩), (112, ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩), (125, ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩), (129, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (134, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (137, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (114, ⟨#[0, 1, 2, 5, 6, 3, 4], #[0, 1, 2, 5, 6, 3, 4]⟩), (120, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (123, ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩), (141, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (144, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (151, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (159, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (167, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (148, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (164, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (156, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (172, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (174, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (178, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (183, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (186, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowWitnessOK targets pattern2 sizeOK2 0 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 4 ⟨701, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (622181) 67108864, #[(⟨6, 701, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 7, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42233, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (Nat × ReplayPermutation) := [(11, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (71, ⟨#[1, 0, 3, 2, 4, 5, 6], #[1, 0, 3, 2, 4, 5, 6]⟩), (75, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩), (85, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (87, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (89, ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩), (93, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (105, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (109, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (100, ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩), (104, ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩), (108, ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩), (112, ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩), (127, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (129, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (135, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (137, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (116, ⟨#[1, 0, 5, 2, 6, 3, 4], #[1, 0, 3, 5, 6, 2, 4]⟩), (120, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (139, ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩), (141, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (149, ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩), (151, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (165, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (167, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (162, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (164, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (170, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (172, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (176, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (178, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (184, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (186, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowWitnessOK targets pattern3 sizeOK3 1 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 4 ⟨701, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (2821495) 67108864, #[(⟨6, 701, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 7, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2926, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (Nat × ReplayPermutation) := [(10, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (74, ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩), (78, ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩), (85, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (87, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (97, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (101, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (105, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (109, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (92, ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩), (96, ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩), (108, ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩), (112, ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩), (132, ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩), (134, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (135, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (137, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (119, ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩), (123, ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩), (139, ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩), (141, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (157, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (159, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (165, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (167, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (154, ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩), (156, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (170, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (172, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (181, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (183, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (184, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (186, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨701, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-141817) 4194304, #[(⟨6, 701, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 7, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6827, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (Nat × ReplayPermutation) := [(9, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (79, ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩), (82, ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩), (89, ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩), (93, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (97, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (101, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (105, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (109, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (124, ⟨#[0, 3, 4, 1, 2, 6, 5], #[0, 3, 4, 1, 2, 6, 5]⟩), (125, ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩), (127, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (129, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (132, ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩), (134, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (135, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (137, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (143, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (144, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (149, ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩), (151, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (157, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (159, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (165, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (167, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (173, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (174, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (176, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (178, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (181, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (183, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (184, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (186, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowWitnessOK targets pattern5 sizeOK5 3 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 4 ⟨701, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-113377) 4194304, #[(⟨6, 701, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 7, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6829, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (Nat × ReplayPermutation) := [(8, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (80, ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩), (83, ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩), (100, ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩), (104, ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩), (92, ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩), (96, ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩), (108, ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩), (112, ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩), (124, ⟨#[0, 3, 4, 1, 2, 6, 5], #[0, 3, 4, 1, 2, 6, 5]⟩), (125, ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩), (127, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (129, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (132, ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩), (134, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (135, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (137, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (146, ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩), (148, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (162, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (164, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (154, ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩), (156, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (170, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (172, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (173, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (174, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (176, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (178, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (181, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (183, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (184, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (186, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowWitnessOK targets pattern6 sizeOK6 4 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  replayPatternAt 4 ⟨701, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (268531) 8388608, #[(⟨6, 701, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 7, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42101, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42233, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (Nat × ReplayPermutation) := [(7, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (113, ⟨#[0, 1, 2, 5, 6, 3, 4], #[0, 1, 2, 5, 6, 3, 4]⟩), (114, ⟨#[0, 1, 2, 5, 6, 3, 4], #[0, 1, 2, 5, 6, 3, 4]⟩), (116, ⟨#[1, 0, 5, 2, 6, 3, 4], #[1, 0, 3, 5, 6, 2, 4]⟩), (120, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (119, ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩), (123, ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩), (139, ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩), (141, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (143, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (144, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (149, ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩), (151, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (157, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (159, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (165, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (167, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (146, ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩), (148, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (162, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (164, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (154, ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩), (156, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (170, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (172, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (173, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (174, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (176, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (178, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (181, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (183, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (184, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (186, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowWitnessOK targets pattern7 sizeOK7 5 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 3 ⟨221, (2, 3), (2, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (477099) 16777216, #[(⟨5, 221, 7, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 221, 7, 7, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 701, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 10, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 10, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 12, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 10, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 11, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (Nat × ReplayPermutation) := [(5, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (15, ⟨#[1, 0, 3, 2, 4, 5], #[1, 0, 3, 2, 4, 5]⟩), (19, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (26, ⟨#[2, 0, 1, 3, 4, 5], #[1, 2, 0, 3, 4, 5]⟩), (37, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (22, ⟨#[2, 0, 4, 1, 3, 5], #[1, 3, 0, 4, 2, 5]⟩), (38, ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩), (48, ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩), (56, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (31, ⟨#[3, 0, 4, 2, 1, 5], #[1, 4, 3, 0, 2, 5]⟩), (50, ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩), (52, ⟨#[1, 2, 0, 5, 3, 4], #[2, 0, 1, 4, 5, 3]⟩), (58, ⟨#[0, 3, 1, 5, 4, 2], #[0, 2, 5, 1, 4, 3]⟩), (41, ⟨#[3, 0, 5, 1, 2, 4], #[1, 3, 4, 0, 5, 2]⟩), (59, ⟨#[2, 0, 5, 1, 4, 3], #[1, 3, 0, 5, 4, 2]⟩), (65, ⟨#[3, 0, 5, 2, 4, 1], #[1, 5, 3, 0, 4, 2]⟩), (68, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨221, (2, 3), (2, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (-208143) 16777216, #[(⟨5, 221, 7, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 221, 7, 7, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 10, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 10, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 12, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 10, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5950, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 11, 11, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (Nat × ReplayPermutation) := [(6, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (14, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (19, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (21, ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩), (37, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (25, ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩), (38, ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩), (47, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (56, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (30, ⟨#[0, 3, 2, 4, 1, 5], #[0, 4, 2, 1, 3, 5]⟩), (50, ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩), (40, ⟨#[0, 4, 1, 5, 2, 3], #[0, 2, 4, 5, 1, 3]⟩), (58, ⟨#[0, 3, 1, 5, 4, 2], #[0, 2, 5, 1, 4, 3]⟩), (53, ⟨#[2, 1, 5, 0, 3, 4], #[3, 1, 0, 4, 5, 2]⟩), (59, ⟨#[2, 0, 5, 1, 4, 3], #[1, 3, 0, 5, 4, 2]⟩), (64, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (68, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨221, (2, 3), (2, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (10845) 67108864, #[(⟨5, 221, 7, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 221, 7, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 762, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 10, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 12, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7100, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 11, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 11, 11, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (Nat × ReplayPermutation) := [(3, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (17, ⟨#[2, 1, 4, 0, 3, 5], #[3, 1, 0, 4, 2, 5]⟩), (25, ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩), (22, ⟨#[2, 0, 4, 1, 3, 5], #[1, 3, 0, 4, 2, 5]⟩), (38, ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩), (43, ⟨#[2, 3, 0, 1, 4, 5], #[2, 3, 0, 1, 4, 5]⟩), (47, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (48, ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩), (56, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (33, ⟨#[3, 2, 4, 0, 1, 5], #[3, 4, 1, 0, 2, 5]⟩), (53, ⟨#[2, 1, 5, 0, 3, 4], #[3, 1, 0, 4, 5, 2]⟩), (41, ⟨#[3, 0, 5, 1, 2, 4], #[1, 3, 4, 0, 5, 2]⟩), (59, ⟨#[2, 0, 5, 1, 4, 3], #[1, 3, 0, 5, 4, 2]⟩), (61, ⟨#[2, 5, 0, 3, 1, 4], #[2, 4, 0, 3, 5, 1]⟩), (64, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (65, ⟨#[3, 0, 5, 2, 4, 1], #[1, 5, 3, 0, 4, 2]⟩), (68, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨221, (2, 3), (2, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-2101921) 67108864, #[(⟨5, 221, 7, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 221, 7, 7, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 762, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 10, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 12, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7100, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 11, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 11, 11, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (Nat × ReplayPermutation) := [(4, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (16, ⟨#[1, 2, 0, 4, 3, 5], #[2, 0, 1, 4, 3, 5]⟩), (21, ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩), (26, ⟨#[2, 0, 1, 3, 4, 5], #[1, 2, 0, 3, 4, 5]⟩), (37, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (43, ⟨#[2, 3, 0, 1, 4, 5], #[2, 3, 0, 1, 4, 5]⟩), (47, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (48, ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩), (56, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (32, ⟨#[2, 3, 0, 4, 1, 5], #[2, 4, 0, 1, 3, 5]⟩), (40, ⟨#[0, 4, 1, 5, 2, 3], #[0, 2, 4, 5, 1, 3]⟩), (52, ⟨#[1, 2, 0, 5, 3, 4], #[2, 0, 1, 4, 5, 3]⟩), (58, ⟨#[0, 3, 1, 5, 4, 2], #[0, 2, 5, 1, 4, 3]⟩), (61, ⟨#[2, 5, 0, 3, 1, 4], #[2, 4, 0, 3, 5, 1]⟩), (64, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (65, ⟨#[3, 0, 5, 2, 4, 1], #[1, 5, 3, 0, 4, 2]⟩), (68, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨221, (2, 3), (2, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (-384285) 67108864, #[(⟨5, 221, 7, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 221, 7, 7, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 1749, 10, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 10, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 10, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5950, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7100, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 11, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 11, 11, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (Nat × ReplayPermutation) := [(2, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (24, ⟨#[1, 3, 2, 4, 0, 5], #[4, 0, 2, 1, 3, 5]⟩), (30, ⟨#[0, 3, 2, 4, 1, 5], #[0, 4, 2, 1, 3, 5]⟩), (31, ⟨#[3, 0, 4, 2, 1, 5], #[1, 4, 3, 0, 2, 5]⟩), (50, ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩), (32, ⟨#[2, 3, 0, 4, 1, 5], #[2, 4, 0, 1, 3, 5]⟩), (40, ⟨#[0, 4, 1, 5, 2, 3], #[0, 2, 4, 5, 1, 3]⟩), (52, ⟨#[1, 2, 0, 5, 3, 4], #[2, 0, 1, 4, 5, 3]⟩), (58, ⟨#[0, 3, 1, 5, 4, 2], #[0, 2, 5, 1, 4, 3]⟩), (33, ⟨#[3, 2, 4, 0, 1, 5], #[3, 4, 1, 0, 2, 5]⟩), (53, ⟨#[2, 1, 5, 0, 3, 4], #[3, 1, 0, 4, 5, 2]⟩), (41, ⟨#[3, 0, 5, 1, 2, 4], #[1, 3, 4, 0, 5, 2]⟩), (59, ⟨#[2, 0, 5, 1, 4, 3], #[1, 3, 0, 5, 4, 2]⟩), (61, ⟨#[2, 5, 0, 3, 1, 4], #[2, 4, 0, 3, 5, 1]⟩), (64, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (65, ⟨#[3, 0, 5, 2, 4, 1], #[1, 5, 3, 0, 4, 2]⟩), (68, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowWitnessOK targets pattern12 sizeOK12 4 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  replayPatternAt 4 ⟨701, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-902667) 33554432, #[(⟨6, 701, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (Nat × ReplayPermutation) := [(15, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (70, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩), (76, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩), (77, ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩), (88, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (81, ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩), (94, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (102, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (110, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (84, ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩), (103, ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩), (95, ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩), (111, ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩), (126, ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩), (130, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (133, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (138, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (115, ⟨#[0, 1, 2, 5, 6, 3, 4], #[0, 1, 2, 5, 6, 3, 4]⟩), (121, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (122, ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩), (142, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (145, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (152, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (160, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (168, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (147, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (163, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (155, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (171, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (175, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (179, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (182, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (187, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowWitnessOK targets pattern13 sizeOK13 0 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 4 ⟨701, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (-185503) 4194304, #[(⟨6, 701, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42233, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (Nat × ReplayPermutation) := [(14, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (72, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩), (76, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩), (86, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (88, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (90, ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩), (94, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (106, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (110, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (99, ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩), (103, ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩), (107, ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩), (111, ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩), (128, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (130, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (136, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (138, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (117, ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩), (121, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (140, ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩), (142, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (150, ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩), (152, ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩), (166, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (168, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (161, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (163, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (169, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (171, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (177, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (179, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (185, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (187, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowWitnessOK targets pattern14 sizeOK14 1 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 4 ⟨701, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-1170373) 33554432, #[(⟨6, 701, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 701, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2926, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44281, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (Nat × ReplayPermutation) := [(13, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (73, ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩), (77, ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩), (86, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (88, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (98, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (102, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (106, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (110, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (91, ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩), (95, ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩), (107, ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩), (111, ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩), (131, ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩), (133, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (136, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (138, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (118, ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩), (122, ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩), (140, ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩), (142, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (158, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (160, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (166, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (168, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (153, ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩), (155, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (169, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (171, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (180, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (182, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (185, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (187, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowWitnessOK targets pattern15 sizeOK15 2 witnesses15 row15 = true := by
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 2 row15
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

end EN.Certificate.ReplayDegreeRows.Rows06048
