module

public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayDegreeMaskMoves.Rows15552
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007
public import EN.Certificate.ReplayPreparedTargets

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows15712

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys0 : List PatternKey := [⟨6, 6007, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6007, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6007, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6007, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6007, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6007, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6007, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6007, 4, 8, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6007, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6007, 4, 10, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6007, 4, 10, #[0, 0, 1, 0, 0, 0]⟩]

theorem keysOK0 : sharedTargetsWithActionsOK (6007 : ActiveMask 4) ReplayCompact.Counts6.actions134 keys0 = true := by
  decide +kernel

def targetPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys0, sharedTargetsWithActionsOK_sound (6007 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions134 ReplayCompact.Counts6.actionsOK134 _ keysOK0⟩

def keys1 : List PatternKey := [⟨7, 39671, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39671, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39671, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39671, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39671, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39671, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39671, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK1 : sharedTargetsOK_seven (39671 : ActiveMask 5) keys1 = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, sharedTargetsOK_seven_sound (39671 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK1⟩

def keys2 : List PatternKey := [⟨7, 40695, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40695, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40695, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40695, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40695, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK2 : sharedTargetsOK_seven (40695 : ActiveMask 5) keys2 = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, sharedTargetsOK_seven_sound (40695 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK2⟩

def keys3 : List PatternKey := [⟨7, 44535, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44535, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44535, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44535, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44535, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44535, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK3 : sharedTargetsOK_seven (44535 : ActiveMask 5) keys3 = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, sharedTargetsOK_seven_sound (44535 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK3⟩

def keys4 : List PatternKey := [⟨7, 48108, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48108, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48108, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48108, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK4 : sharedTargetsOK_seven (48108 : ActiveMask 5) keys4 = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, sharedTargetsOK_seven_sound (48108 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK4⟩

def keys5 : List PatternKey := [⟨7, 48573, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48573, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48573, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48573, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48573, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48573, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48573, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK5 : sharedTargetsOK_seven (48573 : ActiveMask 5) keys5 = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, sharedTargetsOK_seven_sound (48573 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK5⟩

def keys6 : List PatternKey := [⟨7, 48887, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48887, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48887, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48887, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48887, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48887, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48887, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK6 : sharedTargetsOK_seven (48887 : ActiveMask 5) keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, sharedTargetsOK_seven_sound (48887 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK6⟩

def keys7 : List PatternKey := [⟨7, 49085, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49085, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49085, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49085, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49085, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK7 : sharedTargetsOK_seven (49085 : ActiveMask 5) keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, sharedTargetsOK_seven_sound (49085 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK7⟩

def keys8 : List PatternKey := [⟨7, 113967, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113967, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113967, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113967, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113967, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113967, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113967, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK8 : sharedTargetsOK_seven (113967 : ActiveMask 5) keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, sharedTargetsOK_seven_sound (113967 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK8⟩

def keys9 : List PatternKey := [⟨7, 114043, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114043, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114043, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114043, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114043, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114043, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114043, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114043, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114043, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114043, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK9 : sharedTargetsOK_seven (114043 : ActiveMask 5) keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, sharedTargetsOK_seven_sound (114043 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK9⟩

def keys10 : List PatternKey := [⟨7, 114159, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114159, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114159, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK10 : sharedTargetsOK_seven (114159 : ActiveMask 5) keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, sharedTargetsOK_seven_sound (114159 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK10⟩

def keys11 : List PatternKey := [⟨7, 114555, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114555, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114555, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114555, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114555, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114555, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114555, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK11 : sharedTargetsOK_seven (114555 : ActiveMask 5) keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, sharedTargetsOK_seven_sound (114555 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK11⟩

def keys12 : List PatternKey := [⟨7, 376039, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376039, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376039, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376039, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376039, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK12 : sharedTargetsOK_seven (376039 : ActiveMask 5) keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, sharedTargetsOK_seven_sound (376039 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK12⟩

def keys13 : List PatternKey := [⟨7, 376047, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376047, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376047, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376047, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376047, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376047, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376047, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK13 : sharedTargetsOK_seven (376047 : ActiveMask 5) keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, sharedTargetsOK_seven_sound (376047 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK13⟩

def keys14 : List PatternKey := [⟨7, 376056, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376056, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK14 : sharedTargetsOK_seven (376056 : ActiveMask 5) keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, sharedTargetsOK_seven_sound (376056 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK14⟩

def keys15 : List PatternKey := [⟨7, 376303, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376303, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376303, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376303, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376303, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK15 : sharedTargetsOK_seven (376303 : ActiveMask 5) keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, sharedTargetsOK_seven_sound (376303 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK15⟩

def keys16 : List PatternKey := [⟨7, 380731, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380731, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380731, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380731, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380731, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380731, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380731, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK16 : sharedTargetsOK_seven (380731 : ActiveMask 5) keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, sharedTargetsOK_seven_sound (380731 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK16⟩

def keys17 : List PatternKey := [⟨7, 380795, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380795, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380795, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380795, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380795, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK17 : sharedTargetsOK_seven (380795 : ActiveMask 5) keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, sharedTargetsOK_seven_sound (380795 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK17⟩

def keys18 : List PatternKey := [⟨7, 384501, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384501, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384501, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384501, 10, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384501, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384501, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK18 : sharedTargetsOK_seven (384501 : ActiveMask 5) keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, sharedTargetsOK_seven_sound (384501 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK18⟩

def keys19 : List PatternKey := [⟨7, 384503, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384503, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384503, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384503, 10, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384503, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384503, 16, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384503, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK19 : sharedTargetsOK_seven (384503 : ActiveMask 5) keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, sharedTargetsOK_seven_sound (384503 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK19⟩

def keys20 : List PatternKey := [⟨7, 384511, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384511, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384511, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : sharedTargetsOK_seven (384511 : ActiveMask 5) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, sharedTargetsOK_seven_sound (384511 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK20⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨6, 6007, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[0]? = some ⟨6, 6007, 4, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨6, 6007, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[1]? = some ⟨6, 6007, 4, 4, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨6, 6007, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[2]? = some ⟨6, 6007, 4, 4, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨6, 6007, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[3]? = some ⟨6, 6007, 4, 4, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨6, 6007, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[4]? = some ⟨6, 6007, 4, 4, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨6, 6007, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[5]? = some ⟨6, 6007, 4, 8, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨6, 6007, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[6]? = some ⟨6, 6007, 4, 8, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨6, 6007, 4, 8, #[0, 0, 0, 1, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[7]? = some ⟨6, 6007, 4, 8, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨6, 6007, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[8]? = some ⟨6, 6007, 4, 8, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨6, 6007, 4, 10, #[0, 0, 0, 1, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[9]? = some ⟨6, 6007, 4, 10, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨6, 6007, 4, 10, #[0, 0, 1, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[10]? = some ⟨6, 6007, 4, 10, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨7, 39671, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[0]? = some ⟨7, 39671, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨7, 39671, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[1]? = some ⟨7, 39671, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨7, 39671, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[2]? = some ⟨7, 39671, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨7, 39671, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[3]? = some ⟨7, 39671, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨7, 39671, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[4]? = some ⟨7, 39671, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨7, 39671, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[5]? = some ⟨7, 39671, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨7, 39671, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[6]? = some ⟨7, 39671, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨7, 40695, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[0]? = some ⟨7, 40695, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨7, 40695, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[1]? = some ⟨7, 40695, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨7, 40695, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[2]? = some ⟨7, 40695, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨7, 40695, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[3]? = some ⟨7, 40695, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨7, 40695, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[4]? = some ⟨7, 40695, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨7, 44535, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[0]? = some ⟨7, 44535, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨7, 44535, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[1]? = some ⟨7, 44535, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨7, 44535, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[2]? = some ⟨7, 44535, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨7, 44535, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[3]? = some ⟨7, 44535, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨7, 44535, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[4]? = some ⟨7, 44535, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨7, 44535, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[5]? = some ⟨7, 44535, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨7, 48108, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[0]? = some ⟨7, 48108, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨7, 48108, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[1]? = some ⟨7, 48108, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨7, 48108, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[2]? = some ⟨7, 48108, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨7, 48108, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[3]? = some ⟨7, 48108, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨7, 48573, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[0]? = some ⟨7, 48573, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨7, 48573, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[1]? = some ⟨7, 48573, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨7, 48573, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[2]? = some ⟨7, 48573, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨7, 48573, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[3]? = some ⟨7, 48573, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨7, 48573, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[4]? = some ⟨7, 48573, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨7, 48573, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[5]? = some ⟨7, 48573, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨7, 48573, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[6]? = some ⟨7, 48573, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨7, 48887, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[0]? = some ⟨7, 48887, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨7, 48887, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[1]? = some ⟨7, 48887, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨7, 48887, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[2]? = some ⟨7, 48887, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨7, 48887, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[3]? = some ⟨7, 48887, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨7, 48887, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[4]? = some ⟨7, 48887, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨7, 48887, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[5]? = some ⟨7, 48887, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨7, 48887, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[6]? = some ⟨7, 48887, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨7, 49085, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[0]? = some ⟨7, 49085, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨7, 49085, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[1]? = some ⟨7, 49085, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨7, 49085, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[2]? = some ⟨7, 49085, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨7, 49085, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[3]? = some ⟨7, 49085, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨7, 49085, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[4]? = some ⟨7, 49085, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨7, 113967, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[0]? = some ⟨7, 113967, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨7, 113967, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[1]? = some ⟨7, 113967, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨7, 113967, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[2]? = some ⟨7, 113967, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨7, 113967, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[3]? = some ⟨7, 113967, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨7, 113967, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[4]? = some ⟨7, 113967, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨7, 113967, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[5]? = some ⟨7, 113967, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨7, 113967, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[6]? = some ⟨7, 113967, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 114043, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[0]? = some ⟨7, 114043, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 114043, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[1]? = some ⟨7, 114043, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 114043, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[2]? = some ⟨7, 114043, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 114043, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[3]? = some ⟨7, 114043, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 114043, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[4]? = some ⟨7, 114043, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 114043, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[5]? = some ⟨7, 114043, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 114043, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[6]? = some ⟨7, 114043, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 114043, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[7]? = some ⟨7, 114043, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 114043, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[8]? = some ⟨7, 114043, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 114043, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[9]? = some ⟨7, 114043, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 114159, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[0]? = some ⟨7, 114159, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 114159, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[1]? = some ⟨7, 114159, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 114159, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[2]? = some ⟨7, 114159, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 114555, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[0]? = some ⟨7, 114555, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 114555, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[1]? = some ⟨7, 114555, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 114555, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[2]? = some ⟨7, 114555, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 114555, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[3]? = some ⟨7, 114555, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 114555, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[4]? = some ⟨7, 114555, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 114555, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[5]? = some ⟨7, 114555, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 114555, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[6]? = some ⟨7, 114555, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 376039, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[0]? = some ⟨7, 376039, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 376039, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[1]? = some ⟨7, 376039, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 376039, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[2]? = some ⟨7, 376039, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 376039, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[3]? = some ⟨7, 376039, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 376039, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[4]? = some ⟨7, 376039, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 376047, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨7, 376047, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 376047, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[1]? = some ⟨7, 376047, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 376047, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[2]? = some ⟨7, 376047, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 376047, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[3]? = some ⟨7, 376047, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 376047, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[4]? = some ⟨7, 376047, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 376047, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[5]? = some ⟨7, 376047, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 376047, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[6]? = some ⟨7, 376047, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 376056, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨7, 376056, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 376056, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[1]? = some ⟨7, 376056, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 376303, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨7, 376303, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 376303, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[1]? = some ⟨7, 376303, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 376303, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[2]? = some ⟨7, 376303, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 376303, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[3]? = some ⟨7, 376303, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 376303, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[4]? = some ⟨7, 376303, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 380731, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[0]? = some ⟨7, 380731, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 380731, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[1]? = some ⟨7, 380731, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 380731, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[2]? = some ⟨7, 380731, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 380731, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[3]? = some ⟨7, 380731, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 380731, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[4]? = some ⟨7, 380731, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 380731, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[5]? = some ⟨7, 380731, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 380731, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[6]? = some ⟨7, 380731, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 380795, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[0]? = some ⟨7, 380795, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 380795, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[1]? = some ⟨7, 380795, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 380795, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[2]? = some ⟨7, 380795, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 380795, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[3]? = some ⟨7, 380795, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 380795, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[4]? = some ⟨7, 380795, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨7, 384501, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[0]? = some ⟨7, 384501, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target111 : VerifiedReplayKey :=
  ⟨⟨7, 384501, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[1]? = some ⟨7, 384501, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target112 : VerifiedReplayKey :=
  ⟨⟨7, 384501, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[2]? = some ⟨7, 384501, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target113 : VerifiedReplayKey :=
  ⟨⟨7, 384501, 10, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[3]? = some ⟨7, 384501, 10, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target114 : VerifiedReplayKey :=
  ⟨⟨7, 384501, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[4]? = some ⟨7, 384501, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target115 : VerifiedReplayKey :=
  ⟨⟨7, 384501, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[5]? = some ⟨7, 384501, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target116 : VerifiedReplayKey :=
  ⟨⟨7, 384503, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[0]? = some ⟨7, 384503, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target117 : VerifiedReplayKey :=
  ⟨⟨7, 384503, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[1]? = some ⟨7, 384503, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target118 : VerifiedReplayKey :=
  ⟨⟨7, 384503, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[2]? = some ⟨7, 384503, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target119 : VerifiedReplayKey :=
  ⟨⟨7, 384503, 10, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[3]? = some ⟨7, 384503, 10, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target120 : VerifiedReplayKey :=
  ⟨⟨7, 384503, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[4]? = some ⟨7, 384503, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target121 : VerifiedReplayKey :=
  ⟨⟨7, 384503, 16, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[5]? = some ⟨7, 384503, 16, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target122 : VerifiedReplayKey :=
  ⟨⟨7, 384503, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[6]? = some ⟨7, 384503, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target123 : VerifiedReplayKey :=
  ⟨⟨7, 384511, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[0]? = some ⟨7, 384511, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target124 : VerifiedReplayKey :=
  ⟨⟨7, 384511, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[1]? = some ⟨7, 384511, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target125 : VerifiedReplayKey :=
  ⟨⟨7, 384511, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[2]? = some ⟨7, 384511, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 4 ⟨6007, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-410155) 67108864, #[(⟨6, 6007, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 6007, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48887, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48887, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114555, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376047, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376039, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376047, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114555, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380731, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380795, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384501, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384503, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384503, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384511, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove126), (target11, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove77), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove78), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove79), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove80), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove81), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove82), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove83), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove84), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove85), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove86), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove87), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove88), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove89), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove90), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove91), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove92), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove93), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove94), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove95), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove96), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove97), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove98), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove99), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove100), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove101), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove102), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove103), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove104), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove105), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove106), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove107), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove108)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex0 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 4 ⟨6007, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-71405) 16777216, #[(⟨6, 6007, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 6007, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48887, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48887, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114555, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376047, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376039, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376047, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114555, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380731, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380795, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384501, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384503, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384503, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384511, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove126), (target14, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove139), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove78), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove111), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove80), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove140), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove82), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove113), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove84), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove128), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove86), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove115), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove88), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove130), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove90), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove117), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove92), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove136), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove94), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove119), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove96), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove138), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove98), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove121), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove100), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove132), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove102), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove123), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove104), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove134), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove106), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove125), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove108)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex1 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 4 ⟨6007, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-252075) 67108864, #[(⟨6, 6007, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 6007, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39671, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376039, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380731, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384501, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384501, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384503, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380795, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384503, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384503, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384511, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove142), (target16, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove110), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove79), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove111), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove80), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove112), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove83), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove113), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove84), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove114), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove87), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove115), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove88), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove116), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove91), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove117), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove92), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove118), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove95), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove119), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove96), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove120), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove99), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove121), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove100), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove122), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove103), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove123), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove104), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove124), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove107), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove125), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove108)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex2 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def row3 : WeightedRow := ⟨mkRat (-252075) 67108864, #[(⟨6, 6007, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 6007, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39671, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376039, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380731, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384501, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384501, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384503, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380795, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384503, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384503, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384511, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

def pattern4 : Pattern :=
  replayPatternAt 4 ⟨6007, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-9197) 1048576, #[(⟨6, 6007, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 6007, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 48108, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114043, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114043, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114555, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376039, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376056, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380731, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380731, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380795, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380731, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384501, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384501, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384503, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380795, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384503, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384503, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384511, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove126), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove127), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove85), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove128), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove86), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove114), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove87), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove115), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove88), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove129), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove89), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove130), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove90), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove116), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove91), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove117), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove92), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove143), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove101), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove132), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove102), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove122), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove103), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove123), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove104), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove133), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove105), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove134), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove106), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove124), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove107), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove125), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove108)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex4 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 4 ⟨6007, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-71579) 33554432, #[(⟨6, 6007, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 6007, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 48108, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376039, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114043, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114043, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376047, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49085, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376056, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380731, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380731, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380795, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380731, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384501, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384501, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384503, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380795, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384503, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384503, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384511, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove126), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove135), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove93), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove136), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove94), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove118), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove95), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove119), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove96), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove137), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove97), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove138), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove98), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove120), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove99), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove121), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove100), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove143), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove101), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove132), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove102), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove122), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove103), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove123), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove104), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove133), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove105), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove134), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove106), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove124), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove107), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove125), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove108)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex5 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 4 ⟨6007, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-847135) 33554432, #[(⟨6, 6007, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 6007, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48887, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48887, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114555, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376047, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376039, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376047, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114555, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380731, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380795, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384501, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384503, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384503, 16, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384511, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove76), (target12, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove77), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove78), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove79), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove80), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove81), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove82), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove83), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove84), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove85), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove86), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove87), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove88), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove89), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove90), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove91), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove92), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove93), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove94), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove95), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove96), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove97), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove98), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove99), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove100), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove101), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove102), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove103), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove104), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove105), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove106), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove107), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove108)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex0 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def row7 : WeightedRow := ⟨mkRat (-847135) 33554432, #[(⟨6, 6007, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 6007, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48887, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48887, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114555, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376047, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376039, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376047, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114555, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380731, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380795, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384501, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384503, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384503, 16, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384511, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

def pattern8 : Pattern :=
  replayPatternAt 4 ⟨6007, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (-17227) 2097152, #[(⟨6, 6007, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 6007, 4, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39671, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48887, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114159, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114555, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376039, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376303, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376047, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376303, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380731, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384501, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384503, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380795, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384503, 16, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384511, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(target7, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove109), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove110), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove79), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove111), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove80), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove112), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove83), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove113), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove84), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove114), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove87), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove115), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove88), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove116), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove91), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove117), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove92), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove118), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove95), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove119), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove96), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove120), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove99), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove121), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove100), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove122), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove103), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove123), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove104), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove124), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove107), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove125), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove108)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex2 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def row9 : WeightedRow := ⟨mkRat (-17227) 2097152, #[(⟨6, 6007, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 6007, 4, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39671, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48887, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114159, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114555, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376039, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376303, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376047, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376303, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380731, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384501, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384503, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380795, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384503, 16, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384511, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

def pattern10 : Pattern :=
  replayPatternAt 4 ⟨6007, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-710479) 16777216, #[(⟨6, 6007, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 6007, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 48108, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49085, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114043, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 114555, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376039, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376303, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376056, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380731, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380795, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380731, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384501, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 384503, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380795, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384503, 16, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384511, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove126), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove127), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove85), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove128), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove86), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove114), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove87), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove115), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove88), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove129), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove89), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove130), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove90), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove116), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove91), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove117), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove92), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove143), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove101), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove132), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove102), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove122), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove103), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove123), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove104), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove133), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove105), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove134), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove106), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove124), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove107), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove125), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove108)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex4 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 4 ⟨6007, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-1445089) 67108864, #[(⟨6, 6007, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 6007, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 48108, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376039, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114043, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 376047, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49085, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376303, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376056, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380731, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380795, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380731, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384501, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 384503, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380795, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384503, 16, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384511, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove126), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove135), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove93), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove136), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove94), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove118), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove95), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove119), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove96), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove137), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove97), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove138), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove98), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove120), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove99), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove121), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove100), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove143), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove101), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove132), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove102), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove122), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove103), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove123), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove104), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove133), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove105), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove134), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove106), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove124), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove107), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove125), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove108)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex5 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 4 ⟨6007, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (-164965) 16777216, #[(⟨6, 6007, 4, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 6007, 4, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 39671, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44535, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114555, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114043, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376303, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113967, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376039, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380731, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380795, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384501, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384503, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384501, 10, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384503, 10, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384511, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(target10, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove145), (target13, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove77), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove78), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove79), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove80), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove81), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove82), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove83), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove84), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove85), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove86), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove87), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove88), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove89), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove90), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove91), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove92), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove93), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove94), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove95), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove96), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove97), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove98), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove99), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove100), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove101), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove102), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove103), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove104), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove105), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove106), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove107), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove108)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex0 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  replayPatternAt 4 ⟨6007, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-815699) 67108864, #[(⟨6, 6007, 4, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 6007, 4, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39671, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114159, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114555, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376047, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376303, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113967, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376039, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380731, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380795, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384501, 10, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384503, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384501, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384503, 10, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384511, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target9, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove145), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove139), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove78), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove146), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove80), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove140), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove82), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove113), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove84), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove128), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove86), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove115), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove88), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove130), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove90), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove117), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove92), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove136), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove94), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove119), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove96), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove138), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove98), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove121), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove100), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove132), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove102), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove147), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove104), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove134), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove106), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove125), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove108)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex1 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 4 ⟨6007, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (-164965) 16777216, #[(⟨6, 6007, 4, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 6007, 4, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 39671, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40695, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114043, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376039, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376047, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48573, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380731, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384501, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384501, 10, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384503, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380795, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384503, 10, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384511, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(target10, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove145), (target13, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove77), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove78), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove79), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove80), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove81), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove82), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove83), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove84), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove85), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove86), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove87), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove88), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove89), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove90), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove91), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove92), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove93), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove94), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove95), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove96), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove97), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove98), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove99), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove100), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove101), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove102), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove103), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove104), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove105), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove106), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove107), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove108)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex0 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 4 ⟨6007, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-815699) 67108864, #[(⟨6, 6007, 4, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 6007, 4, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39671, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40695, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114555, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376039, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376303, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48573, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380731, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384501, 10, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384501, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384503, 10, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380795, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384503, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384511, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target9, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove145), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove139), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove78), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove146), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove80), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove140), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove82), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove113), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove84), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove128), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove86), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove115), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove88), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove130), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove90), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove117), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove92), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove136), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove94), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove119), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove96), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove138), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove98), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove121), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove100), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove132), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove102), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove147), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove104), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove134), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove106), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove125), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove108)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex1 witnesses15 row15 = true := by
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 1 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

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

end EN.Certificate.ReplayDegreeRows.Rows15712
