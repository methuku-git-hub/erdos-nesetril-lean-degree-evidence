module

public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCompact.Counts6Part018
public import EN.Certificate.ReplayDegreeMaskMoves.Rows17664
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159
public import EN.Certificate.ReplayPreparedTargets

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows17744

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys0 : List PatternKey := [⟨6, 8157, 4, 11, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 8157, 4, 11, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 8157, 11, 11, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 8157, 11, 11, #[0, 0, 0, 0, 1, 0]⟩]

theorem keysOK0 : sharedTargetsWithActionsOK (8157 : ActiveMask 4) ReplayCompact.Counts6.actions149 keys0 = true := by
  decide +kernel

def targetPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys0, sharedTargetsWithActionsOK_sound (8157 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions149 ReplayCompact.Counts6.actionsOK149 _ keysOK0⟩

def keys1 : List PatternKey := [⟨6, 8159, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 8159, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 8159, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 8159, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 8159, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 8159, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 8159, 0, 1, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK1 : sharedTargetsWithActionsOK (8159 : ActiveMask 4) ReplayCompact.Counts6.actions150 keys1 = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, sharedTargetsWithActionsOK_sound (8159 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions150 ReplayCompact.Counts6.actionsOK150 _ keysOK1⟩

def keys2 : List PatternKey := [⟨7, 48061, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48061, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK2 : sharedTargetsOK_seven (48061 : ActiveMask 5) keys2 = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, sharedTargetsOK_seven_sound (48061 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK2⟩

def keys3 : List PatternKey := [⟨7, 48063, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48063, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK3 : sharedTargetsOK_seven (48063 : ActiveMask 5) keys3 = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, sharedTargetsOK_seven_sound (48063 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK3⟩

def keys4 : List PatternKey := [⟨7, 48124, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48124, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK4 : sharedTargetsOK_seven (48124 : ActiveMask 5) keys4 = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, sharedTargetsOK_seven_sound (48124 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK4⟩

def keys5 : List PatternKey := [⟨7, 48125, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48125, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48125, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK5 : sharedTargetsOK_seven (48125 : ActiveMask 5) keys5 = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, sharedTargetsOK_seven_sound (48125 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK5⟩

def keys6 : List PatternKey := [⟨7, 49085, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49085, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK6 : sharedTargetsOK_seven (49085 : ActiveMask 5) keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, sharedTargetsOK_seven_sound (49085 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK6⟩

def keys7 : List PatternKey := [⟨7, 49086, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49086, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK7 : sharedTargetsOK_seven (49086 : ActiveMask 5) keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, sharedTargetsOK_seven_sound (49086 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK7⟩

def keys8 : List PatternKey := [⟨7, 49087, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49087, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49087, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK8 : sharedTargetsOK_seven (49087 : ActiveMask 5) keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, sharedTargetsOK_seven_sound (49087 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK8⟩

def keys9 : List PatternKey := [⟨7, 49150, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49150, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK9 : sharedTargetsOK_seven (49150 : ActiveMask 5) keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, sharedTargetsOK_seven_sound (49150 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK9⟩

def keys10 : List PatternKey := [⟨7, 65469, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 65469, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK10 : sharedTargetsOK_seven (65469 : ActiveMask 5) keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, sharedTargetsOK_seven_sound (65469 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK10⟩

def keys11 : List PatternKey := [⟨7, 65471, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 65471, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK11 : sharedTargetsOK_seven (65471 : ActiveMask 5) keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, sharedTargetsOK_seven_sound (65471 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK11⟩

def keys12 : List PatternKey := [⟨7, 111599, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK12 : sharedTargetsOK_seven (111599 : ActiveMask 5) keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, sharedTargetsOK_seven_sound (111599 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK12⟩

def keys13 : List PatternKey := [⟨7, 112123, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112123, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112123, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK13 : sharedTargetsOK_seven (112123 : ActiveMask 5) keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, sharedTargetsOK_seven_sound (112123 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK13⟩

def keys14 : List PatternKey := [⟨7, 112127, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112127, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK14 : sharedTargetsOK_seven (112127 : ActiveMask 5) keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, sharedTargetsOK_seven_sound (112127 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK14⟩

def keys15 : List PatternKey := [⟨7, 113657, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK15 : sharedTargetsOK_seven (113657 : ActiveMask 5) keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, sharedTargetsOK_seven_sound (113657 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK15⟩

def keys16 : List PatternKey := [⟨7, 114169, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114169, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114169, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114169, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK16 : sharedTargetsOK_seven (114169 : ActiveMask 5) keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, sharedTargetsOK_seven_sound (114169 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK16⟩

def keys17 : List PatternKey := [⟨7, 114171, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114171, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114171, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK17 : sharedTargetsOK_seven (114171 : ActiveMask 5) keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, sharedTargetsOK_seven_sound (114171 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK17⟩

def keys18 : List PatternKey := [⟨7, 114495, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114495, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK18 : sharedTargetsOK_seven (114495 : ActiveMask 5) keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, sharedTargetsOK_seven_sound (114495 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK18⟩

def keys19 : List PatternKey := [⟨7, 114555, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK19 : sharedTargetsOK_seven (114555 : ActiveMask 5) keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, sharedTargetsOK_seven_sound (114555 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK19⟩

def keys20 : List PatternKey := [⟨7, 114558, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : sharedTargetsOK_seven (114558 : ActiveMask 5) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, sharedTargetsOK_seven_sound (114558 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK20⟩

def keys21 : List PatternKey := [⟨7, 122747, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122747, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122747, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122747, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : sharedTargetsOK_seven (122747 : ActiveMask 5) keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, sharedTargetsOK_seven_sound (122747 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK21⟩

def keys22 : List PatternKey := [⟨7, 122750, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122750, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122750, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122750, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122750, 9, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : sharedTargetsOK_seven (122750 : ActiveMask 5) keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, sharedTargetsOK_seven_sound (122750 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK22⟩

def keys23 : List PatternKey := [⟨7, 122751, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122751, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122751, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : sharedTargetsOK_seven (122751 : ActiveMask 5) keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, sharedTargetsOK_seven_sound (122751 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK23⟩

def keys24 : List PatternKey := [⟨7, 122878, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122878, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK24 : sharedTargetsOK_seven (122878 : ActiveMask 5) keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, sharedTargetsOK_seven_sound (122878 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK24⟩

def keys25 : List PatternKey := [⟨7, 128895, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128895, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK25 : sharedTargetsOK_seven (128895 : ActiveMask 5) keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, sharedTargetsOK_seven_sound (128895 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK25⟩

def keys26 : List PatternKey := [⟨7, 128959, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128959, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK26 : sharedTargetsOK_seven (128959 : ActiveMask 5) keys26 = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, sharedTargetsOK_seven_sound (128959 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK26⟩

def keys27 : List PatternKey := [⟨7, 131005, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131005, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131005, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131005, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131005, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK27 : sharedTargetsOK_seven (131005 : ActiveMask 5) keys27 = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, sharedTargetsOK_seven_sound (131005 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK27⟩

def keys28 : List PatternKey := [⟨7, 131007, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131007, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK28 : sharedTargetsOK_seven (131007 : ActiveMask 5) keys28 = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, sharedTargetsOK_seven_sound (131007 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK28⟩

def keys29 : List PatternKey := [⟨7, 259967, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259967, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK29 : sharedTargetsOK_seven (259967 : ActiveMask 5) keys29 = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, sharedTargetsOK_seven_sound (259967 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK29⟩

def keys30 : List PatternKey := [⟨7, 376057, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376057, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK30 : sharedTargetsOK_seven (376057 : ActiveMask 5) keys30 = true := by
  decide +kernel

def targetPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys30, sharedTargetsOK_seven_sound (376057 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK30⟩

def keys31 : List PatternKey := [⟨7, 376059, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376059, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376059, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK31 : sharedTargetsOK_seven (376059 : ActiveMask 5) keys31 = true := by
  decide +kernel

def targetPart31 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys31, sharedTargetsOK_seven_sound (376059 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK31⟩

def keys32 : List PatternKey := [⟨7, 380795, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380795, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380795, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK32 : sharedTargetsOK_seven (380795 : ActiveMask 5) keys32 = true := by
  decide +kernel

def targetPart32 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys32, sharedTargetsOK_seven_sound (380795 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK32⟩

def keys33 : List PatternKey := [⟨7, 380798, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380798, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380798, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380798, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK33 : sharedTargetsOK_seven (380798 : ActiveMask 5) keys33 = true := by
  decide +kernel

def targetPart33 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys33, sharedTargetsOK_seven_sound (380798 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK33⟩

def keys34 : List PatternKey := [⟨7, 380799, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380799, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380799, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK34 : sharedTargetsOK_seven (380799 : ActiveMask 5) keys34 = true := by
  decide +kernel

def targetPart34 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys34, sharedTargetsOK_seven_sound (380799 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK34⟩

def keys35 : List PatternKey := [⟨7, 380926, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380926, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK35 : sharedTargetsOK_seven (380926 : ActiveMask 5) keys35 = true := by
  decide +kernel

def targetPart35 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys35, sharedTargetsOK_seven_sound (380926 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK35⟩

def keys36 : List PatternKey := [⟨7, 384503, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384503, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384503, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK36 : sharedTargetsOK_seven (384503 : ActiveMask 5) keys36 = true := by
  decide +kernel

def targetPart36 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys36, sharedTargetsOK_seven_sound (384503 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK36⟩

def keys37 : List PatternKey := [⟨7, 384765, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384765, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384765, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK37 : sharedTargetsOK_seven (384765 : ActiveMask 5) keys37 = true := by
  decide +kernel

def targetPart37 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys37, sharedTargetsOK_seven_sound (384765 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK37⟩

def keys38 : List PatternKey := [⟨7, 384957, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384957, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK38 : sharedTargetsOK_seven (384957 : ActiveMask 5) keys38 = true := by
  decide +kernel

def targetPart38 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys38, sharedTargetsOK_seven_sound (384957 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK38⟩

def keys39 : List PatternKey := [⟨7, 384958, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384958, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384958, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384958, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK39 : sharedTargetsOK_seven (384958 : ActiveMask 5) keys39 = true := by
  decide +kernel

def targetPart39 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys39, sharedTargetsOK_seven_sound (384958 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK39⟩

def keys40 : List PatternKey := [⟨7, 384959, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384959, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384959, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK40 : sharedTargetsOK_seven (384959 : ActiveMask 5) keys40 = true := by
  decide +kernel

def targetPart40 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys40, sharedTargetsOK_seven_sound (384959 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK40⟩

def keys41 : List PatternKey := [⟨7, 385022, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385022, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK41 : sharedTargetsOK_seven (385022 : ActiveMask 5) keys41 = true := by
  decide +kernel

def targetPart41 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys41, sharedTargetsOK_seven_sound (385022 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK41⟩

def keys42 : List PatternKey := [⟨7, 393149, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 393149, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 393149, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK42 : sharedTargetsOK_seven (393149 : ActiveMask 5) keys42 = true := by
  decide +kernel

def targetPart42 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys42, sharedTargetsOK_seven_sound (393149 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK42⟩

def keys43 : List PatternKey := [⟨7, 393151, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 393151, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK43 : sharedTargetsOK_seven (393151 : ActiveMask 5) keys43 = true := by
  decide +kernel

def targetPart43 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys43, sharedTargetsOK_seven_sound (393151 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK43⟩

def keys44 : List PatternKey := [⟨7, 425917, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 425917, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 425917, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK44 : sharedTargetsOK_seven (425917 : ActiveMask 5) keys44 = true := by
  decide +kernel

def targetPart44 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys44, sharedTargetsOK_seven_sound (425917 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK44⟩

def keys45 : List PatternKey := [⟨7, 425919, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 425919, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK45 : sharedTargetsOK_seven (425919 : ActiveMask 5) keys45 = true := by
  decide +kernel

def targetPart45 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys45, sharedTargetsOK_seven_sound (425919 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK45⟩

def keys46 : List PatternKey := [⟨7, 454525, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454525, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454525, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK46 : sharedTargetsOK_seven (454525 : ActiveMask 5) keys46 = true := by
  decide +kernel

def targetPart46 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys46, sharedTargetsOK_seven_sound (454525 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK46⟩

def keys47 : List PatternKey := [⟨7, 454527, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454527, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454527, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK47 : sharedTargetsOK_seven (454527 : ActiveMask 5) keys47 = true := by
  decide +kernel

def targetPart47 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys47, sharedTargetsOK_seven_sound (454527 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK47⟩

def keys48 : List PatternKey := [⟨7, 454654, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454654, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK48 : sharedTargetsOK_seven (454654 : ActiveMask 5) keys48 = true := by
  decide +kernel

def targetPart48 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys48, sharedTargetsOK_seven_sound (454654 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK48⟩

def keys49 : List PatternKey := [⟨7, 458685, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458685, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458685, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458685, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458685, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458685, 15, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458685, 17, 17, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK49 : sharedTargetsOK_seven (458685 : ActiveMask 5) keys49 = true := by
  decide +kernel

def targetPart49 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys49, sharedTargetsOK_seven_sound (458685 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK49⟩

def keys50 : List PatternKey := [⟨7, 458687, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458687, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK50 : sharedTargetsOK_seven (458687 : ActiveMask 5) keys50 = true := by
  decide +kernel

def targetPart50 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys50, sharedTargetsOK_seven_sound (458687 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK50⟩

def keys51 : List PatternKey := [⟨7, 522111, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522111, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522111, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522111, 10, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522111, 17, 17, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK51 : sharedTargetsOK_seven (522111 : ActiveMask 5) keys51 = true := by
  decide +kernel

def targetPart51 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys51, sharedTargetsOK_seven_sound (522111 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK51⟩

def keys52 : List PatternKey := [⟨7, 522238, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522238, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK52 : sharedTargetsOK_seven (522238 : ActiveMask 5) keys52 = true := by
  decide +kernel

def targetPart52 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys52, sharedTargetsOK_seven_sound (522238 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK52⟩

def keys53 : List PatternKey := [⟨7, 522239, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522239, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK53 : sharedTargetsOK_seven (522239 : ActiveMask 5) keys53 = true := by
  decide +kernel

def targetPart53 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys53, sharedTargetsOK_seven_sound (522239 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK53⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨6, 8157, 4, 11, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[0]? = some ⟨6, 8157, 4, 11, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨6, 8157, 4, 11, #[0, 0, 0, 0, 1, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[1]? = some ⟨6, 8157, 4, 11, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨6, 8157, 11, 11, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[2]? = some ⟨6, 8157, 11, 11, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨6, 8157, 11, 11, #[0, 0, 0, 0, 1, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[3]? = some ⟨6, 8157, 11, 11, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨6, 8159, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[0]? = some ⟨6, 8159, 0, 0, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨6, 8159, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[1]? = some ⟨6, 8159, 0, 0, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨6, 8159, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[2]? = some ⟨6, 8159, 0, 0, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨6, 8159, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[3]? = some ⟨6, 8159, 0, 0, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨6, 8159, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[4]? = some ⟨6, 8159, 0, 0, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨6, 8159, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[5]? = some ⟨6, 8159, 0, 1, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨6, 8159, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[6]? = some ⟨6, 8159, 0, 1, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨7, 48061, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[0]? = some ⟨7, 48061, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨7, 48061, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[1]? = some ⟨7, 48061, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨7, 48063, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[0]? = some ⟨7, 48063, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨7, 48063, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[1]? = some ⟨7, 48063, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨7, 48124, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[0]? = some ⟨7, 48124, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨7, 48124, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[1]? = some ⟨7, 48124, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨7, 48125, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[0]? = some ⟨7, 48125, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨7, 48125, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[1]? = some ⟨7, 48125, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨7, 48125, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[2]? = some ⟨7, 48125, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨7, 49085, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[0]? = some ⟨7, 49085, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨7, 49085, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[1]? = some ⟨7, 49085, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨7, 49086, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[0]? = some ⟨7, 49086, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨7, 49086, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[1]? = some ⟨7, 49086, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨7, 49087, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[0]? = some ⟨7, 49087, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨7, 49087, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[1]? = some ⟨7, 49087, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨7, 49087, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[2]? = some ⟨7, 49087, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨7, 49150, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[0]? = some ⟨7, 49150, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨7, 49150, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[1]? = some ⟨7, 49150, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨7, 65469, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[0]? = some ⟨7, 65469, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨7, 65469, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[1]? = some ⟨7, 65469, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨7, 65471, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[0]? = some ⟨7, 65471, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨7, 65471, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[1]? = some ⟨7, 65471, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨7, 111599, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[0]? = some ⟨7, 111599, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨7, 112123, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨7, 112123, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨7, 112123, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[1]? = some ⟨7, 112123, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨7, 112123, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[2]? = some ⟨7, 112123, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨7, 112127, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨7, 112127, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨7, 112127, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[1]? = some ⟨7, 112127, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨7, 113657, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨7, 113657, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨7, 114169, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[0]? = some ⟨7, 114169, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨7, 114169, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[1]? = some ⟨7, 114169, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨7, 114169, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[2]? = some ⟨7, 114169, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨7, 114169, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[3]? = some ⟨7, 114169, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨7, 114171, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[0]? = some ⟨7, 114171, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨7, 114171, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[1]? = some ⟨7, 114171, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨7, 114171, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[2]? = some ⟨7, 114171, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨7, 114495, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[0]? = some ⟨7, 114495, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨7, 114495, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[1]? = some ⟨7, 114495, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨7, 114555, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[0]? = some ⟨7, 114555, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨7, 114558, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[0]? = some ⟨7, 114558, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨7, 122747, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[0]? = some ⟨7, 122747, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨7, 122747, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[1]? = some ⟨7, 122747, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨7, 122747, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[2]? = some ⟨7, 122747, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨7, 122747, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[3]? = some ⟨7, 122747, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨7, 122750, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[0]? = some ⟨7, 122750, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨7, 122750, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[1]? = some ⟨7, 122750, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨7, 122750, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[2]? = some ⟨7, 122750, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨7, 122750, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[3]? = some ⟨7, 122750, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 122750, 9, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[4]? = some ⟨7, 122750, 9, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 122751, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[0]? = some ⟨7, 122751, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 122751, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[1]? = some ⟨7, 122751, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 122751, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[2]? = some ⟨7, 122751, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 122878, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[0]? = some ⟨7, 122878, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 122878, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[1]? = some ⟨7, 122878, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 128895, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[0]? = some ⟨7, 128895, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 128895, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[1]? = some ⟨7, 128895, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 128959, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[0]? = some ⟨7, 128959, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 128959, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[1]? = some ⟨7, 128959, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 131005, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[0]? = some ⟨7, 131005, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 131005, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[1]? = some ⟨7, 131005, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 131005, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[2]? = some ⟨7, 131005, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 131005, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[3]? = some ⟨7, 131005, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 131005, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[4]? = some ⟨7, 131005, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 131007, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[0]? = some ⟨7, 131007, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 131007, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[1]? = some ⟨7, 131007, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 259967, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[0]? = some ⟨7, 259967, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 259967, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[1]? = some ⟨7, 259967, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 376057, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[0]? = some ⟨7, 376057, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 376057, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[1]? = some ⟨7, 376057, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 376059, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[0]? = some ⟨7, 376059, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 376059, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[1]? = some ⟨7, 376059, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 376059, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[2]? = some ⟨7, 376059, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 380795, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[0]? = some ⟨7, 380795, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 380795, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[1]? = some ⟨7, 380795, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 380795, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[2]? = some ⟨7, 380795, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 380798, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[0]? = some ⟨7, 380798, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 380798, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[1]? = some ⟨7, 380798, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 380798, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[2]? = some ⟨7, 380798, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 380798, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[3]? = some ⟨7, 380798, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 380799, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[0]? = some ⟨7, 380799, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 380799, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[1]? = some ⟨7, 380799, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 380799, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[2]? = some ⟨7, 380799, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 380926, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[0]? = some ⟨7, 380926, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 380926, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[1]? = some ⟨7, 380926, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 384503, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[0]? = some ⟨7, 384503, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 384503, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[1]? = some ⟨7, 384503, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 384503, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[2]? = some ⟨7, 384503, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 384765, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[0]? = some ⟨7, 384765, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 384765, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[1]? = some ⟨7, 384765, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 384765, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[2]? = some ⟨7, 384765, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 384957, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[0]? = some ⟨7, 384957, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 384957, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[1]? = some ⟨7, 384957, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 384958, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[0]? = some ⟨7, 384958, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 384958, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[1]? = some ⟨7, 384958, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 384958, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[2]? = some ⟨7, 384958, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 384958, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[3]? = some ⟨7, 384958, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 384959, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[0]? = some ⟨7, 384959, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 384959, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[1]? = some ⟨7, 384959, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 384959, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[2]? = some ⟨7, 384959, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨7, 385022, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[0]? = some ⟨7, 385022, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target111 : VerifiedReplayKey :=
  ⟨⟨7, 385022, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[1]? = some ⟨7, 385022, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target112 : VerifiedReplayKey :=
  ⟨⟨7, 393149, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[0]? = some ⟨7, 393149, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target113 : VerifiedReplayKey :=
  ⟨⟨7, 393149, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[1]? = some ⟨7, 393149, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target114 : VerifiedReplayKey :=
  ⟨⟨7, 393149, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[2]? = some ⟨7, 393149, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target115 : VerifiedReplayKey :=
  ⟨⟨7, 393151, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[0]? = some ⟨7, 393151, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target116 : VerifiedReplayKey :=
  ⟨⟨7, 393151, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[1]? = some ⟨7, 393151, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target117 : VerifiedReplayKey :=
  ⟨⟨7, 425917, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[0]? = some ⟨7, 425917, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target118 : VerifiedReplayKey :=
  ⟨⟨7, 425917, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[1]? = some ⟨7, 425917, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target119 : VerifiedReplayKey :=
  ⟨⟨7, 425917, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[2]? = some ⟨7, 425917, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target120 : VerifiedReplayKey :=
  ⟨⟨7, 425919, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[0]? = some ⟨7, 425919, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target121 : VerifiedReplayKey :=
  ⟨⟨7, 425919, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[1]? = some ⟨7, 425919, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target122 : VerifiedReplayKey :=
  ⟨⟨7, 454525, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[0]? = some ⟨7, 454525, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target123 : VerifiedReplayKey :=
  ⟨⟨7, 454525, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[1]? = some ⟨7, 454525, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target124 : VerifiedReplayKey :=
  ⟨⟨7, 454525, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[2]? = some ⟨7, 454525, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target125 : VerifiedReplayKey :=
  ⟨⟨7, 454527, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[0]? = some ⟨7, 454527, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target126 : VerifiedReplayKey :=
  ⟨⟨7, 454527, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[1]? = some ⟨7, 454527, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target127 : VerifiedReplayKey :=
  ⟨⟨7, 454527, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[2]? = some ⟨7, 454527, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target128 : VerifiedReplayKey :=
  ⟨⟨7, 454654, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[0]? = some ⟨7, 454654, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target129 : VerifiedReplayKey :=
  ⟨⟨7, 454654, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[1]? = some ⟨7, 454654, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target130 : VerifiedReplayKey :=
  ⟨⟨7, 458685, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _
    (List.mem_of_getElem? (show keys49[0]? = some ⟨7, 458685, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target131 : VerifiedReplayKey :=
  ⟨⟨7, 458685, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _
    (List.mem_of_getElem? (show keys49[1]? = some ⟨7, 458685, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target132 : VerifiedReplayKey :=
  ⟨⟨7, 458685, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _
    (List.mem_of_getElem? (show keys49[2]? = some ⟨7, 458685, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target133 : VerifiedReplayKey :=
  ⟨⟨7, 458685, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _
    (List.mem_of_getElem? (show keys49[3]? = some ⟨7, 458685, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target134 : VerifiedReplayKey :=
  ⟨⟨7, 458685, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _
    (List.mem_of_getElem? (show keys49[4]? = some ⟨7, 458685, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target135 : VerifiedReplayKey :=
  ⟨⟨7, 458685, 15, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _
    (List.mem_of_getElem? (show keys49[5]? = some ⟨7, 458685, 15, 17, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target136 : VerifiedReplayKey :=
  ⟨⟨7, 458685, 17, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _
    (List.mem_of_getElem? (show keys49[6]? = some ⟨7, 458685, 17, 17, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target137 : VerifiedReplayKey :=
  ⟨⟨7, 458687, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[0]? = some ⟨7, 458687, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target138 : VerifiedReplayKey :=
  ⟨⟨7, 458687, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[1]? = some ⟨7, 458687, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target139 : VerifiedReplayKey :=
  ⟨⟨7, 522111, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _
    (List.mem_of_getElem? (show keys51[0]? = some ⟨7, 522111, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target140 : VerifiedReplayKey :=
  ⟨⟨7, 522111, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _
    (List.mem_of_getElem? (show keys51[1]? = some ⟨7, 522111, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target141 : VerifiedReplayKey :=
  ⟨⟨7, 522111, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _
    (List.mem_of_getElem? (show keys51[2]? = some ⟨7, 522111, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target142 : VerifiedReplayKey :=
  ⟨⟨7, 522111, 10, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _
    (List.mem_of_getElem? (show keys51[3]? = some ⟨7, 522111, 10, 17, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target143 : VerifiedReplayKey :=
  ⟨⟨7, 522111, 17, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _
    (List.mem_of_getElem? (show keys51[4]? = some ⟨7, 522111, 17, 17, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target144 : VerifiedReplayKey :=
  ⟨⟨7, 522238, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart52.property _
    (List.mem_of_getElem? (show keys52[0]? = some ⟨7, 522238, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target145 : VerifiedReplayKey :=
  ⟨⟨7, 522238, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart52.property _
    (List.mem_of_getElem? (show keys52[1]? = some ⟨7, 522238, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target146 : VerifiedReplayKey :=
  ⟨⟨7, 522239, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart53.property _
    (List.mem_of_getElem? (show keys53[0]? = some ⟨7, 522239, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target147 : VerifiedReplayKey :=
  ⟨⟨7, 522239, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart53.property _
    (List.mem_of_getElem? (show keys53[1]? = some ⟨7, 522239, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 4 ⟨8157, (0, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-381843) 67108864, #[(⟨6, 8157, 4, 11, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 8157, 4, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 48061, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122747, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 9, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122747, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122747, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384957, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380795, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384958, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384958, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393149, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384958, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65469, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393149, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425917, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522111, 10, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove33), (target11, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove34), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove35), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove36), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove37), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove5), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove6), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove7), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove8), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove38), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove39), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove40), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove41), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove13), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove14), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove15), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove16), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove42), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove43), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove44), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove45), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove21), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove22), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove67), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove24), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove46), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove47), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove48), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove49), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove68), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove30), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove69), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex3 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 4 ⟨8157, (0, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-396945) 33554432, #[(⟨6, 8157, 4, 11, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 8157, 4, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 48124, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380795, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376057, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425917, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122750, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122750, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384958, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380798, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454525, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454525, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 458685, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65469, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393149, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425917, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522111, 10, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove0), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove50), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove51), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove52), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove53), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove17), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove18), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove19), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove20), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove42), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove43), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove44), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove45), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove21), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove22), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove67), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove24), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove54), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove55), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove56), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove57), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove25), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove26), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove78), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove28), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove46), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove47), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove48), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove49), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove68), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove30), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove69), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex5 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 4 ⟨8157, (2, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-199103) 16777216, #[(⟨6, 8157, 11, 11, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 8157, 11, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 48061, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65469, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122747, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 122750, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 131005, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 384957, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384958, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 393149, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114169, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380795, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425917, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 458685, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 522111, 17, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove73), (target12, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove59), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove60), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove2), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove4), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove35), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove37), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove6), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove8), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove61), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove62), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove10), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove12), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove39), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove41), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove14), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove16), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove51), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove53), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove18), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove20), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove43), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove45), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove22), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove24), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove55), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove57), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove26), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove28), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove47), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove49), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove30), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove32)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex0 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def row3 : WeightedRow := ⟨mkRat (-199103) 16777216, #[(⟨6, 8157, 11, 11, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 8157, 11, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 48061, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65469, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122747, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 122750, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 131005, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 384957, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384958, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 393149, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114169, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380795, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425917, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 458685, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 522111, 17, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

def pattern4 : Pattern :=
  replayPatternAt 4 ⟨8157, (2, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-1152815) 33554432, #[(⟨6, 8157, 11, 11, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 8157, 11, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 48124, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65469, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122750, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 131005, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380795, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384958, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 393149, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376057, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 425917, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454525, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 458685, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 522111, 17, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove74), (target16, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove1), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove2), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove3), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove4), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove5), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove6), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove7), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove8), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove9), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove10), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove11), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove12), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove13), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove14), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove15), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove16), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove66), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove18), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove19), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove20), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove21), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove22), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove23), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove24), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove25), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove26), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove27), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove28), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove68), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove30), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove69), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove32)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex2 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 4 ⟨8157, (2, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-199103) 16777216, #[(⟨6, 8157, 11, 11, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 8157, 11, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 48061, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122747, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 114169, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 131005, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 49085, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384957, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380795, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384958, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 393149, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49086, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 458685, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 65469, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425917, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522111, 17, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove73), (target12, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove59), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove60), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove2), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove4), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove35), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove37), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove6), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove8), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove61), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove62), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove10), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove12), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove39), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove41), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove14), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove16), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove51), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove53), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove18), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove20), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove43), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove45), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove22), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove24), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove55), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove57), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove26), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove28), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove47), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove49), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove30), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove32)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex0 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def row6 : WeightedRow := ⟨mkRat (-199103) 16777216, #[(⟨6, 8157, 11, 11, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 8157, 11, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 48061, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122747, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 114169, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 131005, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 49085, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384957, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380795, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384958, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 393149, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49086, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 458685, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 65469, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425917, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522111, 17, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

def pattern7 : Pattern :=
  replayPatternAt 4 ⟨8157, (2, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (-1152815) 33554432, #[(⟨6, 8157, 11, 11, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 8157, 11, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 48124, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380795, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376057, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 425917, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49086, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122750, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 384958, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454525, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 458685, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 65469, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 393149, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522111, 17, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove74), (target16, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove1), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove2), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove3), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove4), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove5), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove6), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove7), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove8), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove9), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove10), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove11), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove12), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove13), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove14), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove15), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove16), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove66), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove18), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove19), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove20), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove21), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove22), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove23), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove24), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove25), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove26), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove27), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove28), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove68), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove30), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove69), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove32)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex2 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 4 ⟨8159, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (-1071093) 33554432, #[(⟨6, 8159, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 8159, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65471, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122751, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122751, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131007, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128895, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393151, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380799, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380799, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425919, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128959, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454527, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454527, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 458687, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 259967, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522111, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522111, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove94), (target13, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove95), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove96), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove97), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove98), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove99), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove100), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove101), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove102), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove103), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove104), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove105), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove106), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove107), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove108), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove109), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove110), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove111), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove112), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove113), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove114), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove115), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove116), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove117), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove118), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove119), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove120), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove121), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove122), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove123), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove124), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove125), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove126)]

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
  replayPatternAt 4 ⟨8159, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (-1665875) 67108864, #[(⟨6, 8159, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 8159, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65471, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122751, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122878, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131007, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384503, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393151, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380799, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425919, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454527, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454654, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 458687, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 458685, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522111, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522238, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target7, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove94), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove127), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove96), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove128), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove98), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove129), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove100), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove130), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove102), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove131), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove104), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove132), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove106), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove133), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove108), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove134), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove110), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove135), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove112), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove136), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove114), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove137), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove116), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove138), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove118), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove139), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove120), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove140), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove122), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove141), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove124), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove142), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove126)]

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
  replayPatternAt 4 ⟨8159, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-488803) 16777216, #[(⟨6, 8159, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 8159, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 48125, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65471, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122751, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122878, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131007, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384503, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393151, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380799, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425919, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454527, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454654, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 458687, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 458685, 17, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522111, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522238, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove94), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove143), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove97), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove128), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove98), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove144), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove101), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove130), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove102), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove145), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove105), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove132), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove106), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove146), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove109), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove134), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove110), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove147), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove113), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove136), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove114), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove148), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove117), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove138), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove118), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove149), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove121), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove140), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove122), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove150), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove125), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove142), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove126)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex2 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 4 ⟨8159, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-1418449) 67108864, #[(⟨6, 8159, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 8159, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 111599, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122751, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122751, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122878, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128895, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384503, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384503, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393151, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128959, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454527, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454527, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522111, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 17, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522111, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522238, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove151), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove152), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove99), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove129), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove100), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove144), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove101), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove130), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove102), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove153), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove107), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove133), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove108), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove146), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove109), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove134), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove110), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove154), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove115), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove137), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove116), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove148), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove117), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove138), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove118), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove155), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove123), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove141), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove124), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove150), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove125), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove142), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove126)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex3 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def row12 : WeightedRow := ⟨mkRat (-1418449) 67108864, #[(⟨6, 8159, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 8159, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 111599, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122751, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122751, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122878, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128895, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384503, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384503, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393151, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128959, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454527, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454527, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522111, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 17, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522111, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522238, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

def pattern13 : Pattern :=
  replayPatternAt 4 ⟨8159, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-811423) 33554432, #[(⟨6, 8159, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 8159, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 113657, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380799, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380799, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425919, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128959, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384765, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454527, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384765, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454527, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454654, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 458687, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131005, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259967, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522111, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 17, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522111, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522238, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove94), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove156), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove111), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove135), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove112), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove147), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove113), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove136), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove114), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove154), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove115), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove137), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove116), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove148), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove117), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove138), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove118), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove157), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove119), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove139), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove120), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove149), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove121), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove140), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove122), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove155), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove123), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove141), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove124), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove150), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove125), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove142), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove126)]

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
  replayPatternAt 4 ⟨8159, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (120851) 67108864, #[(⟨6, 8159, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 8159, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65471, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122751, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 131007, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128895, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 393151, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380799, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 425919, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128959, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454527, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 458687, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 259967, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522111, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522239, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(target10, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove94), (target14, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove95), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove96), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove97), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove98), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove99), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove100), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove101), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove102), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove103), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove104), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove105), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove106), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove107), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove108), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove109), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove110), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove111), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove112), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove113), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove114), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove115), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove116), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove117), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove118), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove119), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove120), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove121), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove122), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove123), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove124), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove125), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove126)]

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
  replayPatternAt 4 ⟨8159, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (143319) 67108864, #[(⟨6, 8159, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 8159, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 48125, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65471, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122751, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122878, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131007, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384503, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393151, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380799, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425919, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454527, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454654, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 458687, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 458685, 15, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522111, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522238, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target9, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove158), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove127), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove96), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove128), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove98), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove129), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove100), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove130), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove102), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove131), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove104), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove132), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove106), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove133), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove108), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove134), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove110), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove135), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove112), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove136), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove114), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove137), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove116), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove138), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove118), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove139), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove120), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove140), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove122), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove141), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove124), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove159), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove126)]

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

end EN.Certificate.ReplayDegreeRows.Rows17744
