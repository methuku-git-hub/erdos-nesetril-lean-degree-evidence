module

public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCompact.Counts6Part018
public import EN.Certificate.ReplayDegreeMaskMoves.Rows17856
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159
public import EN.Certificate.ReplayPreparedTargets

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows17888

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys0 : List PatternKey := [⟨6, 8159, 6, 8, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 8159, 6, 8, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 8159, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 8159, 6, 9, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 8159, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 8159, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 8159, 6, 9, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 8159, 6, 10, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 8159, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 8159, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 8159, 6, 10, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 8159, 6, 11, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 8159, 6, 11, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK0 : sharedTargetsWithActionsOK (8159 : ActiveMask 4) ReplayCompact.Counts6.actions150 keys0 = true := by
  decide +kernel

def targetPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys0, sharedTargetsWithActionsOK_sound (8159 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions150 ReplayCompact.Counts6.actionsOK150 _ keysOK0⟩

def keys1 : List PatternKey := [⟨7, 48063, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48063, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48063, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK1 : sharedTargetsOK_seven (48063 : ActiveMask 5) keys1 = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, sharedTargetsOK_seven_sound (48063 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK1⟩

def keys2 : List PatternKey := [⟨7, 48125, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48125, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48125, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK2 : sharedTargetsOK_seven (48125 : ActiveMask 5) keys2 = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, sharedTargetsOK_seven_sound (48125 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK2⟩

def keys3 : List PatternKey := [⟨7, 49087, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49087, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49087, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49087, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK3 : sharedTargetsOK_seven (49087 : ActiveMask 5) keys3 = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, sharedTargetsOK_seven_sound (49087 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK3⟩

def keys4 : List PatternKey := [⟨7, 49150, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49150, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49150, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK4 : sharedTargetsOK_seven (49150 : ActiveMask 5) keys4 = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, sharedTargetsOK_seven_sound (49150 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK4⟩

def keys5 : List PatternKey := [⟨7, 65471, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 65471, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 65471, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK5 : sharedTargetsOK_seven (65471 : ActiveMask 5) keys5 = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, sharedTargetsOK_seven_sound (65471 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK5⟩

def keys6 : List PatternKey := [⟨7, 111599, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111599, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111599, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111599, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK6 : sharedTargetsOK_seven (111599 : ActiveMask 5) keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, sharedTargetsOK_seven_sound (111599 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK6⟩

def keys7 : List PatternKey := [⟨7, 112127, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112127, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112127, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112127, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112127, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112127, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK7 : sharedTargetsOK_seven (112127 : ActiveMask 5) keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, sharedTargetsOK_seven_sound (112127 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK7⟩

def keys8 : List PatternKey := [⟨7, 113657, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113657, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113657, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK8 : sharedTargetsOK_seven (113657 : ActiveMask 5) keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, sharedTargetsOK_seven_sound (113657 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK8⟩

def keys9 : List PatternKey := [⟨7, 114171, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114171, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114171, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114171, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114171, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114171, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114171, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114171, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK9 : sharedTargetsOK_seven (114171 : ActiveMask 5) keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, sharedTargetsOK_seven_sound (114171 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK9⟩

def keys10 : List PatternKey := [⟨7, 114495, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114495, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114495, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114495, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK10 : sharedTargetsOK_seven (114495 : ActiveMask 5) keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, sharedTargetsOK_seven_sound (114495 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK10⟩

def keys11 : List PatternKey := [⟨7, 114555, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114555, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114555, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK11 : sharedTargetsOK_seven (114555 : ActiveMask 5) keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, sharedTargetsOK_seven_sound (114555 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK11⟩

def keys12 : List PatternKey := [⟨7, 114558, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114558, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114558, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114558, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114558, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK12 : sharedTargetsOK_seven (114558 : ActiveMask 5) keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, sharedTargetsOK_seven_sound (114558 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK12⟩

def keys13 : List PatternKey := [⟨7, 122751, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122751, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122751, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122751, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122751, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122751, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122751, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122751, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122751, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122751, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK13 : sharedTargetsOK_seven (122751 : ActiveMask 5) keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, sharedTargetsOK_seven_sound (122751 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK13⟩

def keys14 : List PatternKey := [⟨7, 122878, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122878, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122878, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122878, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122878, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122878, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK14 : sharedTargetsOK_seven (122878 : ActiveMask 5) keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, sharedTargetsOK_seven_sound (122878 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK14⟩

def keys15 : List PatternKey := [⟨7, 128895, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128895, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128895, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128895, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK15 : sharedTargetsOK_seven (128895 : ActiveMask 5) keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, sharedTargetsOK_seven_sound (128895 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK15⟩

def keys16 : List PatternKey := [⟨7, 128959, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128959, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128959, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128959, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128959, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128959, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128959, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK16 : sharedTargetsOK_seven (128959 : ActiveMask 5) keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, sharedTargetsOK_seven_sound (128959 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK16⟩

def keys17 : List PatternKey := [⟨7, 131005, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131005, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131005, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK17 : sharedTargetsOK_seven (131005 : ActiveMask 5) keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, sharedTargetsOK_seven_sound (131005 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK17⟩

def keys18 : List PatternKey := [⟨7, 131007, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131007, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131007, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131007, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131007, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131007, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK18 : sharedTargetsOK_seven (131007 : ActiveMask 5) keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, sharedTargetsOK_seven_sound (131007 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK18⟩

def keys19 : List PatternKey := [⟨7, 259967, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259967, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259967, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259967, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK19 : sharedTargetsOK_seven (259967 : ActiveMask 5) keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, sharedTargetsOK_seven_sound (259967 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK19⟩

def keys20 : List PatternKey := [⟨7, 376059, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376059, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376059, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376059, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376059, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : sharedTargetsOK_seven (376059 : ActiveMask 5) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, sharedTargetsOK_seven_sound (376059 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK20⟩

def keys21 : List PatternKey := [⟨7, 380799, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380799, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380799, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380799, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380799, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380799, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : sharedTargetsOK_seven (380799 : ActiveMask 5) keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, sharedTargetsOK_seven_sound (380799 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK21⟩

def keys22 : List PatternKey := [⟨7, 380926, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380926, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380926, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380926, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : sharedTargetsOK_seven (380926 : ActiveMask 5) keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, sharedTargetsOK_seven_sound (380926 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK22⟩

def keys23 : List PatternKey := [⟨7, 384503, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384503, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384503, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384503, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384503, 8, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : sharedTargetsOK_seven (384503 : ActiveMask 5) keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, sharedTargetsOK_seven_sound (384503 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK23⟩

def keys24 : List PatternKey := [⟨7, 384765, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384765, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384765, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384765, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384765, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384765, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384765, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384765, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384765, 9, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384765, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK24 : sharedTargetsOK_seven (384765 : ActiveMask 5) keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, sharedTargetsOK_seven_sound (384765 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK24⟩

def keys25 : List PatternKey := [⟨7, 384959, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384959, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384959, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384959, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384959, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384959, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK25 : sharedTargetsOK_seven (384959 : ActiveMask 5) keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, sharedTargetsOK_seven_sound (384959 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK25⟩

def keys26 : List PatternKey := [⟨7, 385022, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385022, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385022, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385022, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK26 : sharedTargetsOK_seven (385022 : ActiveMask 5) keys26 = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, sharedTargetsOK_seven_sound (385022 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK26⟩

def keys27 : List PatternKey := [⟨7, 393151, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 393151, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 393151, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 393151, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK27 : sharedTargetsOK_seven (393151 : ActiveMask 5) keys27 = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, sharedTargetsOK_seven_sound (393151 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK27⟩

def keys28 : List PatternKey := [⟨7, 425919, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 425919, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 425919, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 425919, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK28 : sharedTargetsOK_seven (425919 : ActiveMask 5) keys28 = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, sharedTargetsOK_seven_sound (425919 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK28⟩

def keys29 : List PatternKey := [⟨7, 454527, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454527, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454527, 6, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454527, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454527, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454527, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454527, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454527, 8, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454527, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454527, 10, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454527, 15, 17, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK29 : sharedTargetsOK_seven (454527 : ActiveMask 5) keys29 = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, sharedTargetsOK_seven_sound (454527 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK29⟩

def keys30 : List PatternKey := [⟨7, 454654, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454654, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454654, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454654, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454654, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454654, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454654, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK30 : sharedTargetsOK_seven (454654 : ActiveMask 5) keys30 = true := by
  decide +kernel

def targetPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys30, sharedTargetsOK_seven_sound (454654 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK30⟩

def keys31 : List PatternKey := [⟨7, 458685, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458685, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458685, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458685, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458685, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK31 : sharedTargetsOK_seven (458685 : ActiveMask 5) keys31 = true := by
  decide +kernel

def targetPart31 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys31, sharedTargetsOK_seven_sound (458685 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK31⟩

def keys32 : List PatternKey := [⟨7, 458687, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458687, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458687, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458687, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458687, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458687, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458687, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK32 : sharedTargetsOK_seven (458687 : ActiveMask 5) keys32 = true := by
  decide +kernel

def targetPart32 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys32, sharedTargetsOK_seven_sound (458687 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK32⟩

def keys33 : List PatternKey := [⟨7, 522111, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522111, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522111, 8, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522111, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522111, 10, 17, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK33 : sharedTargetsOK_seven (522111 : ActiveMask 5) keys33 = true := by
  decide +kernel

def targetPart33 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys33, sharedTargetsOK_seven_sound (522111 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK33⟩

def keys34 : List PatternKey := [⟨7, 522238, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522238, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522238, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522238, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK34 : sharedTargetsOK_seven (522238 : ActiveMask 5) keys34 = true := by
  decide +kernel

def targetPart34 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys34, sharedTargetsOK_seven_sound (522238 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK34⟩

def keys35 : List PatternKey := [⟨7, 522239, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522239, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522239, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522239, 12, 17, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK35 : sharedTargetsOK_seven (522239 : ActiveMask 5) keys35 = true := by
  decide +kernel

def targetPart35 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys35, sharedTargetsOK_seven_sound (522239 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK35⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨6, 8159, 6, 8, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[0]? = some ⟨6, 8159, 6, 8, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨6, 8159, 6, 8, #[0, 0, 0, 0, 1, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[1]? = some ⟨6, 8159, 6, 8, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨6, 8159, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[2]? = some ⟨6, 8159, 6, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨6, 8159, 6, 9, #[0, 0, 0, 0, 1, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[3]? = some ⟨6, 8159, 6, 9, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨6, 8159, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[4]? = some ⟨6, 8159, 6, 9, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨6, 8159, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[5]? = some ⟨6, 8159, 6, 9, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨6, 8159, 6, 9, #[1, 0, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[6]? = some ⟨6, 8159, 6, 9, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨6, 8159, 6, 10, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[7]? = some ⟨6, 8159, 6, 10, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨6, 8159, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[8]? = some ⟨6, 8159, 6, 10, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨6, 8159, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[9]? = some ⟨6, 8159, 6, 10, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨6, 8159, 6, 10, #[1, 0, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[10]? = some ⟨6, 8159, 6, 10, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨6, 8159, 6, 11, #[0, 1, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[11]? = some ⟨6, 8159, 6, 11, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨6, 8159, 6, 11, #[1, 0, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[12]? = some ⟨6, 8159, 6, 11, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨7, 48063, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[0]? = some ⟨7, 48063, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨7, 48063, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[1]? = some ⟨7, 48063, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨7, 48063, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[2]? = some ⟨7, 48063, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨7, 48125, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[0]? = some ⟨7, 48125, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨7, 48125, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[1]? = some ⟨7, 48125, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨7, 48125, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[2]? = some ⟨7, 48125, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨7, 49087, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[0]? = some ⟨7, 49087, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨7, 49087, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[1]? = some ⟨7, 49087, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨7, 49087, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[2]? = some ⟨7, 49087, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨7, 49087, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[3]? = some ⟨7, 49087, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨7, 49150, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[0]? = some ⟨7, 49150, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨7, 49150, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[1]? = some ⟨7, 49150, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨7, 49150, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[2]? = some ⟨7, 49150, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨7, 65471, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[0]? = some ⟨7, 65471, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨7, 65471, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[1]? = some ⟨7, 65471, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨7, 65471, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[2]? = some ⟨7, 65471, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨7, 111599, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[0]? = some ⟨7, 111599, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨7, 111599, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[1]? = some ⟨7, 111599, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨7, 111599, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[2]? = some ⟨7, 111599, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨7, 111599, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[3]? = some ⟨7, 111599, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨7, 112127, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[0]? = some ⟨7, 112127, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨7, 112127, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[1]? = some ⟨7, 112127, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨7, 112127, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[2]? = some ⟨7, 112127, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨7, 112127, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[3]? = some ⟨7, 112127, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨7, 112127, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[4]? = some ⟨7, 112127, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨7, 112127, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[5]? = some ⟨7, 112127, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨7, 113657, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[0]? = some ⟨7, 113657, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨7, 113657, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[1]? = some ⟨7, 113657, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨7, 113657, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[2]? = some ⟨7, 113657, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨7, 114171, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[0]? = some ⟨7, 114171, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨7, 114171, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[1]? = some ⟨7, 114171, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨7, 114171, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[2]? = some ⟨7, 114171, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨7, 114171, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[3]? = some ⟨7, 114171, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨7, 114171, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[4]? = some ⟨7, 114171, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨7, 114171, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[5]? = some ⟨7, 114171, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨7, 114171, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[6]? = some ⟨7, 114171, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨7, 114171, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[7]? = some ⟨7, 114171, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨7, 114495, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[0]? = some ⟨7, 114495, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨7, 114495, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[1]? = some ⟨7, 114495, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨7, 114495, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[2]? = some ⟨7, 114495, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨7, 114495, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[3]? = some ⟨7, 114495, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨7, 114555, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[0]? = some ⟨7, 114555, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨7, 114555, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[1]? = some ⟨7, 114555, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨7, 114555, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[2]? = some ⟨7, 114555, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨7, 114558, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[0]? = some ⟨7, 114558, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨7, 114558, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[1]? = some ⟨7, 114558, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 114558, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[2]? = some ⟨7, 114558, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 114558, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[3]? = some ⟨7, 114558, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 114558, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[4]? = some ⟨7, 114558, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 122751, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨7, 122751, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 122751, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[1]? = some ⟨7, 122751, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 122751, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[2]? = some ⟨7, 122751, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 122751, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[3]? = some ⟨7, 122751, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 122751, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[4]? = some ⟨7, 122751, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 122751, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[5]? = some ⟨7, 122751, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 122751, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[6]? = some ⟨7, 122751, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 122751, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[7]? = some ⟨7, 122751, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 122751, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[8]? = some ⟨7, 122751, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 122751, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[9]? = some ⟨7, 122751, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 122878, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨7, 122878, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 122878, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[1]? = some ⟨7, 122878, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 122878, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[2]? = some ⟨7, 122878, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 122878, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[3]? = some ⟨7, 122878, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 122878, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[4]? = some ⟨7, 122878, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 122878, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[5]? = some ⟨7, 122878, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 128895, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨7, 128895, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 128895, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[1]? = some ⟨7, 128895, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 128895, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[2]? = some ⟨7, 128895, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 128895, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[3]? = some ⟨7, 128895, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 128959, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[0]? = some ⟨7, 128959, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 128959, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[1]? = some ⟨7, 128959, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 128959, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[2]? = some ⟨7, 128959, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 128959, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[3]? = some ⟨7, 128959, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 128959, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[4]? = some ⟨7, 128959, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 128959, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[5]? = some ⟨7, 128959, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 128959, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[6]? = some ⟨7, 128959, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 131005, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[0]? = some ⟨7, 131005, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 131005, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[1]? = some ⟨7, 131005, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 131005, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[2]? = some ⟨7, 131005, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 131007, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[0]? = some ⟨7, 131007, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 131007, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[1]? = some ⟨7, 131007, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 131007, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[2]? = some ⟨7, 131007, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 131007, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[3]? = some ⟨7, 131007, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 131007, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[4]? = some ⟨7, 131007, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 131007, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[5]? = some ⟨7, 131007, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 259967, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[0]? = some ⟨7, 259967, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 259967, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[1]? = some ⟨7, 259967, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 259967, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[2]? = some ⟨7, 259967, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 259967, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[3]? = some ⟨7, 259967, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 376059, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[0]? = some ⟨7, 376059, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 376059, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[1]? = some ⟨7, 376059, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 376059, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[2]? = some ⟨7, 376059, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 376059, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[3]? = some ⟨7, 376059, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 376059, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[4]? = some ⟨7, 376059, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 380799, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[0]? = some ⟨7, 380799, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 380799, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[1]? = some ⟨7, 380799, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 380799, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[2]? = some ⟨7, 380799, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨7, 380799, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[3]? = some ⟨7, 380799, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target111 : VerifiedReplayKey :=
  ⟨⟨7, 380799, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[4]? = some ⟨7, 380799, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target112 : VerifiedReplayKey :=
  ⟨⟨7, 380799, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[5]? = some ⟨7, 380799, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target113 : VerifiedReplayKey :=
  ⟨⟨7, 380926, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[0]? = some ⟨7, 380926, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target114 : VerifiedReplayKey :=
  ⟨⟨7, 380926, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[1]? = some ⟨7, 380926, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target115 : VerifiedReplayKey :=
  ⟨⟨7, 380926, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[2]? = some ⟨7, 380926, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target116 : VerifiedReplayKey :=
  ⟨⟨7, 380926, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[3]? = some ⟨7, 380926, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target117 : VerifiedReplayKey :=
  ⟨⟨7, 384503, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[0]? = some ⟨7, 384503, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target118 : VerifiedReplayKey :=
  ⟨⟨7, 384503, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[1]? = some ⟨7, 384503, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target119 : VerifiedReplayKey :=
  ⟨⟨7, 384503, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[2]? = some ⟨7, 384503, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target120 : VerifiedReplayKey :=
  ⟨⟨7, 384503, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[3]? = some ⟨7, 384503, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target121 : VerifiedReplayKey :=
  ⟨⟨7, 384503, 8, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[4]? = some ⟨7, 384503, 8, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target122 : VerifiedReplayKey :=
  ⟨⟨7, 384765, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[0]? = some ⟨7, 384765, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target123 : VerifiedReplayKey :=
  ⟨⟨7, 384765, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[1]? = some ⟨7, 384765, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target124 : VerifiedReplayKey :=
  ⟨⟨7, 384765, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[2]? = some ⟨7, 384765, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target125 : VerifiedReplayKey :=
  ⟨⟨7, 384765, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[3]? = some ⟨7, 384765, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target126 : VerifiedReplayKey :=
  ⟨⟨7, 384765, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[4]? = some ⟨7, 384765, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target127 : VerifiedReplayKey :=
  ⟨⟨7, 384765, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[5]? = some ⟨7, 384765, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target128 : VerifiedReplayKey :=
  ⟨⟨7, 384765, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[6]? = some ⟨7, 384765, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target129 : VerifiedReplayKey :=
  ⟨⟨7, 384765, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[7]? = some ⟨7, 384765, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target130 : VerifiedReplayKey :=
  ⟨⟨7, 384765, 9, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[8]? = some ⟨7, 384765, 9, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target131 : VerifiedReplayKey :=
  ⟨⟨7, 384765, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[9]? = some ⟨7, 384765, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target132 : VerifiedReplayKey :=
  ⟨⟨7, 384959, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[0]? = some ⟨7, 384959, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target133 : VerifiedReplayKey :=
  ⟨⟨7, 384959, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[1]? = some ⟨7, 384959, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target134 : VerifiedReplayKey :=
  ⟨⟨7, 384959, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[2]? = some ⟨7, 384959, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target135 : VerifiedReplayKey :=
  ⟨⟨7, 384959, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[3]? = some ⟨7, 384959, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target136 : VerifiedReplayKey :=
  ⟨⟨7, 384959, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[4]? = some ⟨7, 384959, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target137 : VerifiedReplayKey :=
  ⟨⟨7, 384959, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[5]? = some ⟨7, 384959, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target138 : VerifiedReplayKey :=
  ⟨⟨7, 385022, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[0]? = some ⟨7, 385022, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target139 : VerifiedReplayKey :=
  ⟨⟨7, 385022, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[1]? = some ⟨7, 385022, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target140 : VerifiedReplayKey :=
  ⟨⟨7, 385022, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[2]? = some ⟨7, 385022, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target141 : VerifiedReplayKey :=
  ⟨⟨7, 385022, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[3]? = some ⟨7, 385022, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target142 : VerifiedReplayKey :=
  ⟨⟨7, 393151, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[0]? = some ⟨7, 393151, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target143 : VerifiedReplayKey :=
  ⟨⟨7, 393151, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[1]? = some ⟨7, 393151, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target144 : VerifiedReplayKey :=
  ⟨⟨7, 393151, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[2]? = some ⟨7, 393151, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target145 : VerifiedReplayKey :=
  ⟨⟨7, 393151, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[3]? = some ⟨7, 393151, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target146 : VerifiedReplayKey :=
  ⟨⟨7, 425919, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[0]? = some ⟨7, 425919, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target147 : VerifiedReplayKey :=
  ⟨⟨7, 425919, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[1]? = some ⟨7, 425919, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target148 : VerifiedReplayKey :=
  ⟨⟨7, 425919, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[2]? = some ⟨7, 425919, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target149 : VerifiedReplayKey :=
  ⟨⟨7, 425919, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[3]? = some ⟨7, 425919, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target150 : VerifiedReplayKey :=
  ⟨⟨7, 454527, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[0]? = some ⟨7, 454527, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target151 : VerifiedReplayKey :=
  ⟨⟨7, 454527, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[1]? = some ⟨7, 454527, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target152 : VerifiedReplayKey :=
  ⟨⟨7, 454527, 6, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[2]? = some ⟨7, 454527, 6, 17, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target153 : VerifiedReplayKey :=
  ⟨⟨7, 454527, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[3]? = some ⟨7, 454527, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target154 : VerifiedReplayKey :=
  ⟨⟨7, 454527, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[4]? = some ⟨7, 454527, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target155 : VerifiedReplayKey :=
  ⟨⟨7, 454527, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[5]? = some ⟨7, 454527, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target156 : VerifiedReplayKey :=
  ⟨⟨7, 454527, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[6]? = some ⟨7, 454527, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target157 : VerifiedReplayKey :=
  ⟨⟨7, 454527, 8, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[7]? = some ⟨7, 454527, 8, 17, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target158 : VerifiedReplayKey :=
  ⟨⟨7, 454527, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[8]? = some ⟨7, 454527, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target159 : VerifiedReplayKey :=
  ⟨⟨7, 454527, 10, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[9]? = some ⟨7, 454527, 10, 17, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target160 : VerifiedReplayKey :=
  ⟨⟨7, 454527, 15, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[10]? = some ⟨7, 454527, 15, 17, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target161 : VerifiedReplayKey :=
  ⟨⟨7, 454654, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[0]? = some ⟨7, 454654, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target162 : VerifiedReplayKey :=
  ⟨⟨7, 454654, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[1]? = some ⟨7, 454654, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target163 : VerifiedReplayKey :=
  ⟨⟨7, 454654, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[2]? = some ⟨7, 454654, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target164 : VerifiedReplayKey :=
  ⟨⟨7, 454654, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[3]? = some ⟨7, 454654, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target165 : VerifiedReplayKey :=
  ⟨⟨7, 454654, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[4]? = some ⟨7, 454654, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target166 : VerifiedReplayKey :=
  ⟨⟨7, 454654, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[5]? = some ⟨7, 454654, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target167 : VerifiedReplayKey :=
  ⟨⟨7, 454654, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[6]? = some ⟨7, 454654, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target168 : VerifiedReplayKey :=
  ⟨⟨7, 458685, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[0]? = some ⟨7, 458685, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target169 : VerifiedReplayKey :=
  ⟨⟨7, 458685, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[1]? = some ⟨7, 458685, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target170 : VerifiedReplayKey :=
  ⟨⟨7, 458685, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[2]? = some ⟨7, 458685, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target171 : VerifiedReplayKey :=
  ⟨⟨7, 458685, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[3]? = some ⟨7, 458685, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target172 : VerifiedReplayKey :=
  ⟨⟨7, 458685, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[4]? = some ⟨7, 458685, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target173 : VerifiedReplayKey :=
  ⟨⟨7, 458687, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[0]? = some ⟨7, 458687, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target174 : VerifiedReplayKey :=
  ⟨⟨7, 458687, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[1]? = some ⟨7, 458687, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target175 : VerifiedReplayKey :=
  ⟨⟨7, 458687, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[2]? = some ⟨7, 458687, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target176 : VerifiedReplayKey :=
  ⟨⟨7, 458687, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[3]? = some ⟨7, 458687, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target177 : VerifiedReplayKey :=
  ⟨⟨7, 458687, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[4]? = some ⟨7, 458687, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target178 : VerifiedReplayKey :=
  ⟨⟨7, 458687, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[5]? = some ⟨7, 458687, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target179 : VerifiedReplayKey :=
  ⟨⟨7, 458687, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[6]? = some ⟨7, 458687, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target180 : VerifiedReplayKey :=
  ⟨⟨7, 522111, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[0]? = some ⟨7, 522111, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target181 : VerifiedReplayKey :=
  ⟨⟨7, 522111, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[1]? = some ⟨7, 522111, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target182 : VerifiedReplayKey :=
  ⟨⟨7, 522111, 8, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[2]? = some ⟨7, 522111, 8, 17, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target183 : VerifiedReplayKey :=
  ⟨⟨7, 522111, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[3]? = some ⟨7, 522111, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target184 : VerifiedReplayKey :=
  ⟨⟨7, 522111, 10, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[4]? = some ⟨7, 522111, 10, 17, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target185 : VerifiedReplayKey :=
  ⟨⟨7, 522238, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[0]? = some ⟨7, 522238, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target186 : VerifiedReplayKey :=
  ⟨⟨7, 522238, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[1]? = some ⟨7, 522238, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target187 : VerifiedReplayKey :=
  ⟨⟨7, 522238, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[2]? = some ⟨7, 522238, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target188 : VerifiedReplayKey :=
  ⟨⟨7, 522238, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[3]? = some ⟨7, 522238, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target189 : VerifiedReplayKey :=
  ⟨⟨7, 522239, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[0]? = some ⟨7, 522239, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target190 : VerifiedReplayKey :=
  ⟨⟨7, 522239, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[1]? = some ⟨7, 522239, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target191 : VerifiedReplayKey :=
  ⟨⟨7, 522239, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[2]? = some ⟨7, 522239, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target192 : VerifiedReplayKey :=
  ⟨⟨7, 522239, 12, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[3]? = some ⟨7, 522239, 12, 17, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 4 ⟨8159, (1, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-1544779) 67108864, #[(⟨6, 8159, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 8159, 6, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 111599, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122751, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122751, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122878, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128895, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384503, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384503, 8, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393151, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128959, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454527, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454527, 15, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522111, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522111, 10, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522238, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove0), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove49), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove50), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove51), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove52), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove9), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove10), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove64), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove12), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove37), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove38), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove39), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove40), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove13), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove14), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove15), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove16), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove53), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove54), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove55), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove74), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove25), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove75), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove65), (target177, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove28), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove45), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove46), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove47), (target180, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove77), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove29), (target184, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove30), (target185, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove31), (target189, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex4 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 4 ⟨8159, (1, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-1347885) 67108864, #[(⟨6, 8159, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 8159, 6, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 113657, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380799, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380799, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425919, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128959, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454527, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454527, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128959, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454527, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454527, 15, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522111, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522111, 10, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522238, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove0), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove57), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove58), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove59), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove60), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove17), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove18), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove19), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove20), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove41), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove42), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove43), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove73), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove21), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove22), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove23), (target173, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove24), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove53), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove54), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove55), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove74), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove25), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove75), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove65), (target177, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove28), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove45), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove46), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove47), (target180, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove77), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove29), (target184, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove30), (target185, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove31), (target189, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex5 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 4 ⟨8159, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-155583) 8388608, #[(⟨6, 8159, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 8159, 6, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65471, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122751, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131007, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122751, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131007, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128895, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 393151, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380799, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 425919, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128959, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454527, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 458687, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128959, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454527, 10, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 458687, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522111, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522239, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove0), (target13, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove61), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove62), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove2), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove4), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove34), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove36), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove6), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove8), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove50), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove52), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove10), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove12), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove38), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove40), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove14), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove16), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove58), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove60), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove18), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove72), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove42), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove44), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove22), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove24), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove54), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove74), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove75), (target178, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove76), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove46), (target180, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove48), (target180, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove30), (target190, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove32)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex0 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 4 ⟨8159, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-850423) 67108864, #[(⟨6, 8159, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 8159, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65471, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122751, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122878, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122751, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122878, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384503, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393151, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380799, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425919, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454527, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 9, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454527, 10, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522111, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522238, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove69), (target16, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove63), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove62), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove3), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove4), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove35), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove36), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove7), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove8), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove51), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove52), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove11), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove12), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove39), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove40), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove15), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove16), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove59), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove60), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove19), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove72), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove43), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove44), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove23), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove24), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove55), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove74), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove27), (target178, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove76), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove47), (target180, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove48), (target186, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove31), (target190, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove32)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex1 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def row4 : WeightedRow := ⟨mkRat (-850423) 67108864, #[(⟨6, 8159, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 8159, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65471, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122751, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122878, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122751, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122878, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384503, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393151, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380799, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425919, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454527, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 9, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454527, 10, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522111, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522238, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

def pattern5 : Pattern :=
  replayPatternAt 4 ⟨8159, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-484721) 67108864, #[(⟨6, 8159, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 8159, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 111599, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122751, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122878, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128895, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384503, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384959, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 385022, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393151, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128959, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454527, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454654, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522111, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522238, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove0), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove33), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove34), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove35), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove36), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove5), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove6), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove7), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove8), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove37), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove38), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove39), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove40), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove13), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove14), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove15), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove16), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove41), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove42), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove43), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove44), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove21), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove22), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove23), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove24), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove45), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove46), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove47), (target180, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove48), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove29), (target180, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove30), (target186, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove31), (target190, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove32)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex3 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 4 ⟨8159, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-976751) 67108864, #[(⟨6, 8159, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 8159, 6, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 111599, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122751, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122878, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128895, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384503, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384959, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 385022, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393151, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128959, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 9, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454527, 10, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454654, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522111, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522238, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove0), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove49), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove50), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove51), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove52), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove9), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove10), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove11), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove12), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove37), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove38), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove39), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove40), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove13), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove14), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove15), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove16), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove53), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove54), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove55), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove74), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove25), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove75), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove27), (target178, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove76), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove45), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove46), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove47), (target180, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove48), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove29), (target180, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove30), (target186, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove31), (target190, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove32)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex4 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  replayPatternAt 4 ⟨8159, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (-998781) 67108864, #[(⟨6, 8159, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 8159, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 113657, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380799, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380926, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425919, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128959, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454527, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454654, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128959, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 9, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454527, 10, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454654, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522111, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522238, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove0), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove57), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove58), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove59), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove60), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove17), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove18), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove19), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove72), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove41), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove42), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove43), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove44), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove21), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove22), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove23), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove24), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove53), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove54), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove55), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove74), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove25), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove75), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove27), (target178, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove76), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove45), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove46), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove47), (target180, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove48), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove29), (target180, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove30), (target186, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove31), (target190, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove32)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex5 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 4 ⟨8159, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (-937715) 67108864, #[(⟨6, 8159, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 8159, 6, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65471, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122751, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122751, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131007, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128895, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 393151, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380799, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 425919, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128959, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454527, 6, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454527, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 458687, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 259967, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522111, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522239, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(target10, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove0), (target14, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove61), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove62), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove78), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove4), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove34), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove36), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove6), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove8), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove79), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove52), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove10), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove80), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove38), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove40), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove81), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove16), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove58), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove60), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove82), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove72), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove42), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove73), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove22), (target176, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove24), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove83), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove56), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove75), (target176, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove84), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove46), (target181, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove48), (target181, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove85), (target191, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove32)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex0 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  replayPatternAt 4 ⟨8159, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (-117651) 8388608, #[(⟨6, 8159, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 8159, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65471, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122751, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122878, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131007, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114171, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122751, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384503, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393151, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380799, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425919, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454527, 6, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 458687, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384765, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454527, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522111, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522238, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target9, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove86), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove63), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove62), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove3), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove4), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove35), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove36), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove7), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove8), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove51), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove52), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove87), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove80), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove39), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove40), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove15), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove16), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove59), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove60), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove19), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove72), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove43), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove73), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove23), (target176, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove24), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove55), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove56), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove88), (target176, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove84), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove47), (target181, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove48), (target187, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove31), (target191, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove32)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex1 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 4 ⟨8159, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-117651) 8388608, #[(⟨6, 8159, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 8159, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65471, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122751, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122878, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131007, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114171, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122751, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384503, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393151, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380799, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425919, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454527, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 458687, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384765, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454527, 6, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522111, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522238, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target9, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove86), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove63), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove62), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove3), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove4), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove35), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove36), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove7), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove8), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove51), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove52), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove87), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove80), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove39), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove40), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove15), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove16), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove59), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove60), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove19), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove72), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove43), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove73), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove23), (target176, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove24), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove55), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove56), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove88), (target176, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove84), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove47), (target181, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove48), (target187, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove31), (target191, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove32)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex1 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 4 ⟨8159, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-914579) 67108864, #[(⟨6, 8159, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 8159, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 111599, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122751, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122751, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122878, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128895, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384503, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384959, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 385022, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393151, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128959, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454527, 6, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454527, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522111, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522238, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove86), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove33), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove34), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove35), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove36), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove5), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove6), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove7), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove8), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove37), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove38), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove39), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove40), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove89), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove81), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove15), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove16), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove41), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove42), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove43), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove73), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove21), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove22), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove23), (target176, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove24), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove45), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove46), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove47), (target181, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove48), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove90), (target181, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove85), (target187, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove31), (target191, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove32)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex3 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 4 ⟨8159, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (-914579) 67108864, #[(⟨6, 8159, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 8159, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 111599, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122751, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122751, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122878, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128895, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384503, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384959, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 385022, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393151, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128959, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454527, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454527, 6, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522111, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522238, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove86), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove33), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove34), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove35), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove36), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove5), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove6), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove7), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove8), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove37), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove38), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove39), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove40), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove89), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove81), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove15), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove16), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove41), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove42), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove43), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove73), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove21), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove22), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove23), (target176, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove24), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove45), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove46), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove47), (target181, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove48), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove90), (target181, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove85), (target187, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove31), (target191, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove32)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex3 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  replayPatternAt 4 ⟨8159, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-398459) 33554432, #[(⟨6, 8159, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 8159, 6, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 113657, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380799, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380926, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425919, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128959, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384765, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454527, 6, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384765, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454527, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454654, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 458687, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131005, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522111, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522238, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target7, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove0), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove57), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove58), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove59), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove60), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove91), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove82), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove19), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove72), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove41), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove42), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove43), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove73), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove21), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove22), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove23), (target176, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove24), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove92), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove83), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove55), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove56), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove25), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove75), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove88), (target176, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove84), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove45), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove46), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove47), (target181, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove48), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove90), (target181, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove85), (target187, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove31), (target191, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove32)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex5 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 4 ⟨8159, (1, 3), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (-1330363) 67108864, #[(⟨6, 8159, 6, 11, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 8159, 6, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65471, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122751, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122751, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122751, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122751, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128895, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393151, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380799, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380799, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425919, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128959, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454527, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454527, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128959, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454527, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454527, 8, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522111, 8, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522111, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 12, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(target12, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove0), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove61), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove62), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove2), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove4), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove34), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove36), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove6), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove8), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove50), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove52), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove10), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove12), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove38), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove40), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove14), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove16), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove93), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove60), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove18), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove72), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove42), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove73), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove94), (target175, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove24), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove83), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove74), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove75), (target179, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove76), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove46), (target182, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove48), (target183, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove30), (target192, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove32)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex0 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 4 ⟨8159, (1, 3), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-185467) 8388608, #[(⟨6, 8159, 6, 11, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 8159, 6, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65471, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122751, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122878, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122751, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122878, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384503, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393151, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380799, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425919, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454527, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454527, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522111, 8, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522238, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 12, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target11, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove0), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove63), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove62), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove3), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove4), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove35), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove36), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove7), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove8), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove51), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove52), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove64), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove12), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove39), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove40), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove15), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove16), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove59), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove60), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove95), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove72), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove43), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove73), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove23), (target175, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove24), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove55), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove74), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove88), (target179, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove76), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove47), (target182, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove48), (target188, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove31), (target192, EN.Certificate.ReplayDegreeMaskMoves.Rows17856.maskMove32)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows17888
