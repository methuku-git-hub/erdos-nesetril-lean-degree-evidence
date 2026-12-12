module

public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size5Part004
public import EN.Certificate.ReplayCatalogueKeys.Size6Part005
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayDegreeMaskMoves.Rows10176
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780
public import EN.Certificate.ReplayPreparedTargets

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows10288

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys21 : List PatternKey := [⟨6, 5875, 0, 0, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK21 : sharedTargetsWithActionsOK (5875 : ActiveMask 4) ReplayCompact.Counts6.actions121 keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, sharedTargetsWithActionsOK_sound (5875 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions121 ReplayCompact.Counts6.actionsOK121 _ keysOK21⟩

def keys22 : List PatternKey := [⟨6, 5879, 0, 0, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK22 : sharedTargetsWithActionsOK (5879 : ActiveMask 4) ReplayCompact.Counts6.actions122 keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, sharedTargetsWithActionsOK_sound (5879 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions122 ReplayCompact.Counts6.actionsOK122 _ keysOK22⟩

def keys23 : List PatternKey := [⟨6, 5911, 1, 1, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK23 : sharedTargetsWithActionsOK (5911 : ActiveMask 4) ReplayCompact.Counts6.actions126 keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, sharedTargetsWithActionsOK_sound (5911 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions126 ReplayCompact.Counts6.actionsOK126 _ keysOK23⟩

def keys24 : List PatternKey := [⟨6, 5943, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 5943, 2, 2, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK24 : sharedTargetsWithActionsOK (5943 : ActiveMask 4) ReplayCompact.Counts6.actions129 keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, sharedTargetsWithActionsOK_sound (5943 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions129 ReplayCompact.Counts6.actionsOK129 _ keysOK24⟩

def keys25 : List PatternKey := [⟨6, 5948, 2, 2, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK25 : sharedTargetsWithActionsOK (5948 : ActiveMask 4) ReplayCompact.Counts6.actions130 keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, sharedTargetsWithActionsOK_sound (5948 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions130 ReplayCompact.Counts6.actionsOK130 _ keysOK25⟩

def keys26 : List PatternKey := [⟨6, 5949, 2, 2, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK26 : sharedTargetsWithActionsOK (5949 : ActiveMask 4) ReplayCompact.Counts6.actions131 keys26 = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, sharedTargetsWithActionsOK_sound (5949 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions131 ReplayCompact.Counts6.actionsOK131 _ keysOK26⟩

def keys27 : List PatternKey := [⟨6, 6007, 1, 1, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK27 : sharedTargetsWithActionsOK (6007 : ActiveMask 4) ReplayCompact.Counts6.actions134 keys27 = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, sharedTargetsWithActionsOK_sound (6007 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions134 ReplayCompact.Counts6.actionsOK134 _ keysOK27⟩

def keys28 : List PatternKey := [⟨6, 6010, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6010, 3, 3, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK28 : sharedTargetsWithActionsOK (6010 : ActiveMask 4) ReplayCompact.Counts6.actions135 keys28 = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, sharedTargetsWithActionsOK_sound (6010 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions135 ReplayCompact.Counts6.actionsOK135 _ keysOK28⟩

def keys29 : List PatternKey := [⟨6, 6011, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6011, 3, 3, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK29 : sharedTargetsWithActionsOK (6011 : ActiveMask 4) ReplayCompact.Counts6.actions136 keys29 = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, sharedTargetsWithActionsOK_sound (6011 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions136 ReplayCompact.Counts6.actionsOK136 _ keysOK29⟩

def keys30 : List PatternKey := [⟨6, 6014, 5, 5, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK30 : sharedTargetsWithActionsOK (6014 : ActiveMask 4) ReplayCompact.Counts6.actions137 keys30 = true := by
  decide +kernel

def targetPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys30, sharedTargetsWithActionsOK_sound (6014 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions137 ReplayCompact.Counts6.actionsOK137 _ keysOK30⟩

def keys31 : List PatternKey := [⟨6, 6015, 5, 5, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK31 : sharedTargetsWithActionsOK (6015 : ActiveMask 4) ReplayCompact.Counts6.actions138 keys31 = true := by
  decide +kernel

def targetPart31 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys31, sharedTargetsWithActionsOK_sound (6015 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions138 ReplayCompact.Counts6.actionsOK138 _ keysOK31⟩

def keys32 : List PatternKey := [⟨7, 6644, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK32 : sharedTargetsOK_seven (6644 : ActiveMask 5) keys32 = true := by
  decide +kernel

def targetPart32 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys32, sharedTargetsOK_seven_sound (6644 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK32⟩

def keys33 : List PatternKey := [⟨7, 6830, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6830, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK33 : sharedTargetsOK_seven (6830 : ActiveMask 5) keys33 = true := by
  decide +kernel

def targetPart33 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys33, sharedTargetsOK_seven_sound (6830 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK33⟩

def keys34 : List PatternKey := [⟨7, 7156, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7156, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK34 : sharedTargetsOK_seven (7156 : ActiveMask 5) keys34 = true := by
  decide +kernel

def targetPart34 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys34, sharedTargetsOK_seven_sound (7156 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK34⟩

def keys35 : List PatternKey := [⟨7, 7861, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK35 : sharedTargetsOK_seven (7861 : ActiveMask 5) keys35 = true := by
  decide +kernel

def targetPart35 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys35, sharedTargetsOK_seven_sound (7861 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK35⟩

def keys36 : List PatternKey := [⟨7, 15340, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK36 : sharedTargetsOK_seven (15340 : ActiveMask 5) keys36 = true := by
  decide +kernel

def targetPart36 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys36, sharedTargetsOK_seven_sound (15340 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK36⟩

def keys37 : List PatternKey := [⟨7, 39463, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39463, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK37 : sharedTargetsOK_seven (39463 : ActiveMask 5) keys37 = true := by
  decide +kernel

def targetPart37 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys37, sharedTargetsOK_seven_sound (39463 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK37⟩

def keys38 : List PatternKey := [⟨7, 39532, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK38 : sharedTargetsOK_seven (39532 : ActiveMask 5) keys38 = true := by
  decide +kernel

def targetPart38 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys38, sharedTargetsOK_seven_sound (39532 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK38⟩

def keys39 : List PatternKey := [⟨7, 39664, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK39 : sharedTargetsOK_seven (39664 : ActiveMask 5) keys39 = true := by
  decide +kernel

def targetPart39 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys39, sharedTargetsOK_seven_sound (39664 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK39⟩

def keys40 : List PatternKey := [⟨7, 39665, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39665, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK40 : sharedTargetsOK_seven (39665 : ActiveMask 5) keys40 = true := by
  decide +kernel

def targetPart40 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys40, sharedTargetsOK_seven_sound (39665 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK40⟩

def keys41 : List PatternKey := [⟨7, 39672, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39672, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK41 : sharedTargetsOK_seven (39672 : ActiveMask 5) keys41 = true := by
  decide +kernel

def targetPart41 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys41, sharedTargetsOK_seven_sound (39672 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK41⟩

def keys42 : List PatternKey := [⟨7, 40502, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40502, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK42 : sharedTargetsOK_seven (40502 : ActiveMask 5) keys42 = true := by
  decide +kernel

def targetPart42 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys42, sharedTargetsOK_seven_sound (40502 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK42⟩

def keys43 : List PatternKey := [⟨7, 42221, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42221, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42221, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42221, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK43 : sharedTargetsOK_seven (42221 : ActiveMask 5) keys43 = true := by
  decide +kernel

def targetPart43 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys43, sharedTargetsOK_seven_sound (42221 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK43⟩

def keys44 : List PatternKey := [⟨7, 42414, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42414, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK44 : sharedTargetsOK_seven (42414 : ActiveMask 5) keys44 = true := by
  decide +kernel

def targetPart44 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys44, sharedTargetsOK_seven_sound (42414 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK44⟩

def keys45 : List PatternKey := [⟨7, 44008, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44008, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44008, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44008, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK45 : sharedTargetsOK_seven (44008 : ActiveMask 5) keys45 = true := by
  decide +kernel

def targetPart45 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys45, sharedTargetsOK_seven_sound (44008 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK45⟩

def keys46 : List PatternKey := [⟨7, 44012, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44012, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44012, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44012, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK46 : sharedTargetsOK_seven (44012 : ActiveMask 5) keys46 = true := by
  decide +kernel

def targetPart46 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys46, sharedTargetsOK_seven_sound (44012 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK46⟩

def keys47 : List PatternKey := [⟨7, 44024, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44024, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44024, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44024, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK47 : sharedTargetsOK_seven (44024 : ActiveMask 5) keys47 = true := by
  decide +kernel

def targetPart47 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys47, sharedTargetsOK_seven_sound (44024 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK47⟩

def keys48 : List PatternKey := [⟨7, 44342, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44342, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44342, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44342, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK48 : sharedTargetsOK_seven (44342 : ActiveMask 5) keys48 = true := by
  decide +kernel

def targetPart48 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys48, sharedTargetsOK_seven_sound (44342 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK48⟩

def keys49 : List PatternKey := [⟨7, 44461, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44461, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK49 : sharedTargetsOK_seven (44461 : ActiveMask 5) keys49 = true := by
  decide +kernel

def targetPart49 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys49, sharedTargetsOK_seven_sound (44461 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK49⟩

def keys50 : List PatternKey := [⟨7, 44857, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44857, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK50 : sharedTargetsOK_seven (44857 : ActiveMask 5) keys50 = true := by
  decide +kernel

def targetPart50 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys50, sharedTargetsOK_seven_sound (44857 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK50⟩

def keys51 : List PatternKey := [⟨7, 48049, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48049, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK51 : sharedTargetsOK_seven (48049 : ActiveMask 5) keys51 = true := by
  decide +kernel

def targetPart51 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys51, sharedTargetsOK_seven_sound (48049 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK51⟩

def keys52 : List PatternKey := [⟨7, 48108, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48108, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK52 : sharedTargetsOK_seven (48108 : ActiveMask 5) keys52 = true := by
  decide +kernel

def targetPart52 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys52, sharedTargetsOK_seven_sound (48108 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK52⟩

def keys53 : List PatternKey := [⟨7, 48112, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48112, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK53 : sharedTargetsOK_seven (48112 : ActiveMask 5) keys53 = true := by
  decide +kernel

def targetPart53 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys53, sharedTargetsOK_seven_sound (48112 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK53⟩

def keys54 : List PatternKey := [⟨7, 48116, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48116, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK54 : sharedTargetsOK_seven (48116 : ActiveMask 5) keys54 = true := by
  decide +kernel

def targetPart54 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys54, sharedTargetsOK_seven_sound (48116 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK54⟩

def keys55 : List PatternKey := [⟨7, 48560, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK55 : sharedTargetsOK_seven (48560 : ActiveMask 5) keys55 = true := by
  decide +kernel

def targetPart55 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys55, sharedTargetsOK_seven_sound (48560 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK55⟩

def keys56 : List PatternKey := [⟨7, 48689, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48689, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK56 : sharedTargetsOK_seven (48689 : ActiveMask 5) keys56 = true := by
  decide +kernel

def targetPart56 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys56, sharedTargetsOK_seven_sound (48689 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK56⟩

def keys57 : List PatternKey := [⟨7, 48693, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48693, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48693, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48693, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK57 : sharedTargetsOK_seven (48693 : ActiveMask 5) keys57 = true := by
  decide +kernel

def targetPart57 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys57, sharedTargetsOK_seven_sound (48693 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK57⟩

def keys58 : List PatternKey := [⟨7, 48694, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48694, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48694, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48694, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK58 : sharedTargetsOK_seven (48694 : ActiveMask 5) keys58 = true := by
  decide +kernel

def targetPart58 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys58, sharedTargetsOK_seven_sound (48694 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK58⟩

def keys59 : List PatternKey := [⟨7, 48700, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48700, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK59 : sharedTargetsOK_seven (48700 : ActiveMask 5) keys59 = true := by
  decide +kernel

def targetPart59 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys59, sharedTargetsOK_seven_sound (48700 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK59⟩

def keys60 : List PatternKey := [⟨7, 48821, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48821, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK60 : sharedTargetsOK_seven (48821 : ActiveMask 5) keys60 = true := by
  decide +kernel

def targetPart60 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys60, sharedTargetsOK_seven_sound (48821 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK60⟩

def keys61 : List PatternKey := [⟨7, 58997, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 58997, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 58997, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 58997, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK61 : sharedTargetsOK_seven (58997 : ActiveMask 5) keys61 = true := by
  decide +kernel

def targetPart61 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys61, sharedTargetsOK_seven_sound (58997 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK61⟩

def keys62 : List PatternKey := [⟨7, 111594, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111594, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111594, 7, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111594, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK62 : sharedTargetsOK_seven (111594 : ActiveMask 5) keys62 = true := by
  decide +kernel

def targetPart62 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys62, sharedTargetsOK_seven_sound (111594 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK62⟩

def keys63 : List PatternKey := [⟨7, 111979, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111979, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK63 : sharedTargetsOK_seven (111979 : ActiveMask 5) keys63 = true := by
  decide +kernel

def targetPart63 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys63, sharedTargetsOK_seven_sound (111979 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK63⟩

def keys64 : List PatternKey := [⟨7, 113640, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113640, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK64 : sharedTargetsOK_seven (113640 : ActiveMask 5) keys64 = true := by
  decide +kernel

def targetPart64 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys64, sharedTargetsOK_seven_sound (113640 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK64⟩

def keys65 : List PatternKey := [⟨7, 113641, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113641, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK65 : sharedTargetsOK_seven (113641 : ActiveMask 5) keys65 = true := by
  decide +kernel

def targetPart65 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys65, sharedTargetsOK_seven_sound (113641 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK65⟩

def keys66 : List PatternKey := [⟨7, 113961, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113961, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK66 : sharedTargetsOK_seven (113961 : ActiveMask 5) keys66 = true := by
  decide +kernel

def targetPart66 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys66, sharedTargetsOK_seven_sound (113961 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK66⟩

def keys67 : List PatternKey := [⟨7, 113963, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113963, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113963, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113963, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK67 : sharedTargetsOK_seven (113963 : ActiveMask 5) keys67 = true := by
  decide +kernel

def targetPart67 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys67, sharedTargetsOK_seven_sound (113963 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK67⟩

def keys68 : List PatternKey := [⟨7, 113967, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113967, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK68 : sharedTargetsOK_seven (113967 : ActiveMask 5) keys68 = true := by
  decide +kernel

def targetPart68 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys68, sharedTargetsOK_seven_sound (113967 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK68⟩

def keys69 : List PatternKey := [⟨7, 113969, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113969, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK69 : sharedTargetsOK_seven (113969 : ActiveMask 5) keys69 = true := by
  decide +kernel

def targetPart69 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys69, sharedTargetsOK_seven_sound (113969 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK69⟩

def keys70 : List PatternKey := [⟨7, 113970, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113970, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113970, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113970, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK70 : sharedTargetsOK_seven (113970 : ActiveMask 5) keys70 = true := by
  decide +kernel

def targetPart70 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys70, sharedTargetsOK_seven_sound (113970 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK70⟩

def keys71 : List PatternKey := [⟨7, 113971, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113971, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113971, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113971, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK71 : sharedTargetsOK_seven (113971 : ActiveMask 5) keys71 = true := by
  decide +kernel

def targetPart71 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys71, sharedTargetsOK_seven_sound (113971 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK71⟩

def keys72 : List PatternKey := [⟨7, 113974, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113974, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK72 : sharedTargetsOK_seven (113974 : ActiveMask 5) keys72 = true := by
  decide +kernel

def targetPart72 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys72, sharedTargetsOK_seven_sound (113974 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK72⟩

def keys73 : List PatternKey := [⟨7, 113975, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113975, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK73 : sharedTargetsOK_seven (113975 : ActiveMask 5) keys73 = true := by
  decide +kernel

def targetPart73 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys73, sharedTargetsOK_seven_sound (113975 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK73⟩

def keys74 : List PatternKey := [⟨7, 113977, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113977, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK74 : sharedTargetsOK_seven (113977 : ActiveMask 5) keys74 = true := by
  decide +kernel

def targetPart74 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys74, sharedTargetsOK_seven_sound (113977 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK74⟩

def keys75 : List PatternKey := [⟨7, 113978, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113978, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113978, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113978, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK75 : sharedTargetsOK_seven (113978 : ActiveMask 5) keys75 = true := by
  decide +kernel

def targetPart75 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys75, sharedTargetsOK_seven_sound (113978 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK75⟩

def keys76 : List PatternKey := [⟨7, 113979, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113979, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113979, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113979, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK76 : sharedTargetsOK_seven (113979 : ActiveMask 5) keys76 = true := by
  decide +kernel

def targetPart76 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys76, sharedTargetsOK_seven_sound (113979 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK76⟩

def keys77 : List PatternKey := [⟨7, 113982, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113982, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK77 : sharedTargetsOK_seven (113982 : ActiveMask 5) keys77 = true := by
  decide +kernel

def targetPart77 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys77, sharedTargetsOK_seven_sound (113982 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK77⟩

def keys78 : List PatternKey := [⟨7, 113983, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113983, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK78 : sharedTargetsOK_seven (113983 : ActiveMask 5) keys78 = true := by
  decide +kernel

def targetPart78 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys78, sharedTargetsOK_seven_sound (113983 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK78⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨4, 31, 1, 1, #[0, 0, 1, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size4.keys31[56]? = some ⟨4, 31, 1, 1, #[0, 0, 1, 1]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨4, 31, 1, 1, #[0, 0, 2, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size4.keys31[58]? = some ⟨4, 31, 1, 1, #[0, 0, 2, 0]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨4, 31, 1, 1, #[0, 1, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size4.keys31[64]? = some ⟨4, 31, 1, 1, #[0, 1, 1, 0]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨4, 31, 1, 1, #[1, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size4.keys31[74]? = some ⟨4, 31, 1, 1, #[1, 0, 1, 0]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨5, 63, 1, 1, #[0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys63[80]? = some ⟨5, 63, 1, 1, #[0, 0, 1, 0, 0]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨5, 63, 4, 4, #[0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys63[217]? = some ⟨5, 63, 4, 4, #[0, 0, 1, 0, 0]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨5, 127, 1, 1, #[0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys127_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys127[28]? = some ⟨5, 127, 1, 1, #[0, 0, 1, 0, 0]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨5, 187, 0, 0, #[0, 0, 0, 0, 2]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys187[2]? = some ⟨5, 187, 0, 0, #[0, 0, 0, 0, 2]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨5, 187, 0, 0, #[0, 0, 0, 1, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys187[4]? = some ⟨5, 187, 0, 0, #[0, 0, 0, 1, 1]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨5, 187, 0, 0, #[0, 0, 1, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys187[7]? = some ⟨5, 187, 0, 0, #[0, 0, 1, 0, 1]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨5, 187, 0, 0, #[0, 1, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys187[11]? = some ⟨5, 187, 0, 0, #[0, 1, 0, 0, 1]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨5, 187, 0, 0, #[1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys187[15]? = some ⟨5, 187, 0, 0, #[1, 0, 0, 0, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨5, 187, 0, 0, #[1, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys187[16]? = some ⟨5, 187, 0, 0, #[1, 0, 0, 0, 1]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨5, 187, 5, 5, #[0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys187[214]? = some ⟨5, 187, 5, 5, #[0, 0, 0, 1, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨5, 223, 0, 0, #[0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys223[10]? = some ⟨5, 223, 0, 0, #[0, 1, 0, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨5, 223, 2, 2, #[0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys223[142]? = some ⟨5, 223, 2, 2, #[0, 0, 0, 1, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨5, 223, 4, 4, #[0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys223[240]? = some ⟨5, 223, 4, 4, #[0, 0, 1, 0, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨5, 223, 6, 6, #[0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys223[271]? = some ⟨5, 223, 6, 6, #[0, 0, 0, 0, 1]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨5, 254, 1, 1, #[1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys254[15]? = some ⟨5, 254, 1, 1, #[1, 0, 0, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨5, 255, 1, 1, #[0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys255[67]? = some ⟨5, 255, 1, 1, #[0, 0, 1, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨5, 255, 3, 3, #[0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys255[191]? = some ⟨5, 255, 3, 3, #[0, 0, 0, 0, 1]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨5, 495, 0, 0, #[0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys495[7]? = some ⟨5, 495, 0, 0, #[0, 1, 0, 0, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨5, 495, 5, 5, #[0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys495[86]? = some ⟨5, 495, 5, 5, #[0, 0, 0, 1, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨5, 511, 2, 2, #[0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys511[64]? = some ⟨5, 511, 2, 2, #[0, 0, 0, 1, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨6, 635, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys635_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys635[1]? = some ⟨6, 635, 0, 0, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨6, 695, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys695[2]? = some ⟨6, 695, 0, 0, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨6, 695, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys695[156]? = some ⟨6, 695, 5, 5, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨6, 758, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys758_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys758[1]? = some ⟨6, 758, 1, 1, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨6, 763, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys763[1]? = some ⟨6, 763, 0, 0, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨6, 763, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys763[57]? = some ⟨6, 763, 1, 1, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨6, 766, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys766[1]? = some ⟨6, 766, 1, 1, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨6, 955, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys955[25]? = some ⟨6, 955, 1, 1, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨6, 1780, 5, 7, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1780[72]? = some ⟨6, 1780, 5, 7, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨6, 1780, 5, 7, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1780[73]? = some ⟨6, 1780, 5, 7, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨6, 1780, 5, 7, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1780[74]? = some ⟨6, 1780, 5, 7, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨6, 1780, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1780[81]? = some ⟨6, 1780, 6, 6, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨6, 1780, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1780[82]? = some ⟨6, 1780, 6, 6, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨6, 1780, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1780[83]? = some ⟨6, 1780, 6, 6, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨6, 1780, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1780[84]? = some ⟨6, 1780, 6, 6, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨6, 1781, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1781[1]? = some ⟨6, 1781, 0, 0, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨6, 1781, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1781[57]? = some ⟨6, 1781, 2, 2, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨6, 1783, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1783[1]? = some ⟨6, 1783, 0, 0, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨6, 1789, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1789[1]? = some ⟨6, 1789, 0, 0, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨6, 1789, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1789[40]? = some ⟨6, 1789, 2, 2, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨6, 1885, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1885[60]? = some ⟨6, 1885, 2, 2, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨6, 1885, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1885[186]? = some ⟨6, 1885, 6, 6, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨6, 2013, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2013_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2013[28]? = some ⟨6, 2013, 2, 2, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨6, 5875, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[0]? = some ⟨6, 5875, 0, 0, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨6, 5879, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[0]? = some ⟨6, 5879, 0, 0, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨6, 5911, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[0]? = some ⟨6, 5911, 1, 1, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨6, 5943, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[0]? = some ⟨6, 5943, 1, 1, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨6, 5943, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[1]? = some ⟨6, 5943, 2, 2, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨6, 5948, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[0]? = some ⟨6, 5948, 2, 2, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨6, 5949, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[0]? = some ⟨6, 5949, 2, 2, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨6, 6007, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[0]? = some ⟨6, 6007, 1, 1, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨6, 6010, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[0]? = some ⟨6, 6010, 1, 1, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨6, 6010, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[1]? = some ⟨6, 6010, 3, 3, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨6, 6011, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[0]? = some ⟨6, 6011, 1, 1, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨6, 6011, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[1]? = some ⟨6, 6011, 3, 3, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨6, 6014, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[0]? = some ⟨6, 6014, 5, 5, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨6, 6015, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[0]? = some ⟨6, 6015, 5, 5, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 6644, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[0]? = some ⟨7, 6644, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 6830, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[0]? = some ⟨7, 6830, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 6830, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[1]? = some ⟨7, 6830, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 7156, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[0]? = some ⟨7, 7156, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 7156, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[1]? = some ⟨7, 7156, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 7861, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[0]? = some ⟨7, 7861, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 15340, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[0]? = some ⟨7, 15340, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 39463, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[0]? = some ⟨7, 39463, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 39463, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[1]? = some ⟨7, 39463, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 39532, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[0]? = some ⟨7, 39532, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 39664, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[0]? = some ⟨7, 39664, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 39665, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[0]? = some ⟨7, 39665, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 39665, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[1]? = some ⟨7, 39665, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 39672, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[0]? = some ⟨7, 39672, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 39672, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[1]? = some ⟨7, 39672, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 40502, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[0]? = some ⟨7, 40502, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 40502, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[1]? = some ⟨7, 40502, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 42221, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[0]? = some ⟨7, 42221, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 42221, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[1]? = some ⟨7, 42221, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 42221, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[2]? = some ⟨7, 42221, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 42221, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[3]? = some ⟨7, 42221, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 42414, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[0]? = some ⟨7, 42414, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 42414, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[1]? = some ⟨7, 42414, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 44008, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[0]? = some ⟨7, 44008, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 44008, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[1]? = some ⟨7, 44008, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 44008, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[2]? = some ⟨7, 44008, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 44008, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[3]? = some ⟨7, 44008, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 44012, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[0]? = some ⟨7, 44012, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 44012, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[1]? = some ⟨7, 44012, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 44012, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[2]? = some ⟨7, 44012, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 44012, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[3]? = some ⟨7, 44012, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 44024, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[0]? = some ⟨7, 44024, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 44024, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[1]? = some ⟨7, 44024, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 44024, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[2]? = some ⟨7, 44024, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 44024, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[3]? = some ⟨7, 44024, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 44342, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[0]? = some ⟨7, 44342, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 44342, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[1]? = some ⟨7, 44342, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 44342, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[2]? = some ⟨7, 44342, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 44342, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[3]? = some ⟨7, 44342, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 44461, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _
    (List.mem_of_getElem? (show keys49[0]? = some ⟨7, 44461, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 44461, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _
    (List.mem_of_getElem? (show keys49[1]? = some ⟨7, 44461, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 44857, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[0]? = some ⟨7, 44857, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 44857, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[1]? = some ⟨7, 44857, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 48049, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _
    (List.mem_of_getElem? (show keys51[0]? = some ⟨7, 48049, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 48049, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _
    (List.mem_of_getElem? (show keys51[1]? = some ⟨7, 48049, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 48108, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart52.property _
    (List.mem_of_getElem? (show keys52[0]? = some ⟨7, 48108, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 48108, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart52.property _
    (List.mem_of_getElem? (show keys52[1]? = some ⟨7, 48108, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 48112, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart53.property _
    (List.mem_of_getElem? (show keys53[0]? = some ⟨7, 48112, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 48112, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart53.property _
    (List.mem_of_getElem? (show keys53[1]? = some ⟨7, 48112, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨7, 48116, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart54.property _
    (List.mem_of_getElem? (show keys54[0]? = some ⟨7, 48116, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target111 : VerifiedReplayKey :=
  ⟨⟨7, 48116, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart54.property _
    (List.mem_of_getElem? (show keys54[1]? = some ⟨7, 48116, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target112 : VerifiedReplayKey :=
  ⟨⟨7, 48560, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart55.property _
    (List.mem_of_getElem? (show keys55[0]? = some ⟨7, 48560, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target113 : VerifiedReplayKey :=
  ⟨⟨7, 48689, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart56.property _
    (List.mem_of_getElem? (show keys56[0]? = some ⟨7, 48689, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target114 : VerifiedReplayKey :=
  ⟨⟨7, 48689, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart56.property _
    (List.mem_of_getElem? (show keys56[1]? = some ⟨7, 48689, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target115 : VerifiedReplayKey :=
  ⟨⟨7, 48693, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart57.property _
    (List.mem_of_getElem? (show keys57[0]? = some ⟨7, 48693, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target116 : VerifiedReplayKey :=
  ⟨⟨7, 48693, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart57.property _
    (List.mem_of_getElem? (show keys57[1]? = some ⟨7, 48693, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target117 : VerifiedReplayKey :=
  ⟨⟨7, 48693, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart57.property _
    (List.mem_of_getElem? (show keys57[2]? = some ⟨7, 48693, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target118 : VerifiedReplayKey :=
  ⟨⟨7, 48693, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart57.property _
    (List.mem_of_getElem? (show keys57[3]? = some ⟨7, 48693, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target119 : VerifiedReplayKey :=
  ⟨⟨7, 48694, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart58.property _
    (List.mem_of_getElem? (show keys58[0]? = some ⟨7, 48694, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target120 : VerifiedReplayKey :=
  ⟨⟨7, 48694, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart58.property _
    (List.mem_of_getElem? (show keys58[1]? = some ⟨7, 48694, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target121 : VerifiedReplayKey :=
  ⟨⟨7, 48694, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart58.property _
    (List.mem_of_getElem? (show keys58[2]? = some ⟨7, 48694, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target122 : VerifiedReplayKey :=
  ⟨⟨7, 48694, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart58.property _
    (List.mem_of_getElem? (show keys58[3]? = some ⟨7, 48694, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target123 : VerifiedReplayKey :=
  ⟨⟨7, 48700, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart59.property _
    (List.mem_of_getElem? (show keys59[0]? = some ⟨7, 48700, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target124 : VerifiedReplayKey :=
  ⟨⟨7, 48700, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart59.property _
    (List.mem_of_getElem? (show keys59[1]? = some ⟨7, 48700, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target125 : VerifiedReplayKey :=
  ⟨⟨7, 48821, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart60.property _
    (List.mem_of_getElem? (show keys60[0]? = some ⟨7, 48821, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target126 : VerifiedReplayKey :=
  ⟨⟨7, 48821, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart60.property _
    (List.mem_of_getElem? (show keys60[1]? = some ⟨7, 48821, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target127 : VerifiedReplayKey :=
  ⟨⟨7, 58997, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart61.property _
    (List.mem_of_getElem? (show keys61[0]? = some ⟨7, 58997, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target128 : VerifiedReplayKey :=
  ⟨⟨7, 58997, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart61.property _
    (List.mem_of_getElem? (show keys61[1]? = some ⟨7, 58997, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target129 : VerifiedReplayKey :=
  ⟨⟨7, 58997, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart61.property _
    (List.mem_of_getElem? (show keys61[2]? = some ⟨7, 58997, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target130 : VerifiedReplayKey :=
  ⟨⟨7, 58997, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart61.property _
    (List.mem_of_getElem? (show keys61[3]? = some ⟨7, 58997, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target131 : VerifiedReplayKey :=
  ⟨⟨7, 111594, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart62.property _
    (List.mem_of_getElem? (show keys62[0]? = some ⟨7, 111594, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target132 : VerifiedReplayKey :=
  ⟨⟨7, 111594, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart62.property _
    (List.mem_of_getElem? (show keys62[1]? = some ⟨7, 111594, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target133 : VerifiedReplayKey :=
  ⟨⟨7, 111594, 7, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart62.property _
    (List.mem_of_getElem? (show keys62[2]? = some ⟨7, 111594, 7, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target134 : VerifiedReplayKey :=
  ⟨⟨7, 111594, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart62.property _
    (List.mem_of_getElem? (show keys62[3]? = some ⟨7, 111594, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target135 : VerifiedReplayKey :=
  ⟨⟨7, 111979, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart63.property _
    (List.mem_of_getElem? (show keys63[0]? = some ⟨7, 111979, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target136 : VerifiedReplayKey :=
  ⟨⟨7, 111979, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart63.property _
    (List.mem_of_getElem? (show keys63[1]? = some ⟨7, 111979, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target137 : VerifiedReplayKey :=
  ⟨⟨7, 113640, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart64.property _
    (List.mem_of_getElem? (show keys64[0]? = some ⟨7, 113640, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target138 : VerifiedReplayKey :=
  ⟨⟨7, 113640, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart64.property _
    (List.mem_of_getElem? (show keys64[1]? = some ⟨7, 113640, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target139 : VerifiedReplayKey :=
  ⟨⟨7, 113641, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart65.property _
    (List.mem_of_getElem? (show keys65[0]? = some ⟨7, 113641, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target140 : VerifiedReplayKey :=
  ⟨⟨7, 113641, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart65.property _
    (List.mem_of_getElem? (show keys65[1]? = some ⟨7, 113641, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target141 : VerifiedReplayKey :=
  ⟨⟨7, 113961, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart66.property _
    (List.mem_of_getElem? (show keys66[0]? = some ⟨7, 113961, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target142 : VerifiedReplayKey :=
  ⟨⟨7, 113961, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart66.property _
    (List.mem_of_getElem? (show keys66[1]? = some ⟨7, 113961, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target143 : VerifiedReplayKey :=
  ⟨⟨7, 113963, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart67.property _
    (List.mem_of_getElem? (show keys67[0]? = some ⟨7, 113963, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target144 : VerifiedReplayKey :=
  ⟨⟨7, 113963, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart67.property _
    (List.mem_of_getElem? (show keys67[1]? = some ⟨7, 113963, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target145 : VerifiedReplayKey :=
  ⟨⟨7, 113963, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart67.property _
    (List.mem_of_getElem? (show keys67[2]? = some ⟨7, 113963, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target146 : VerifiedReplayKey :=
  ⟨⟨7, 113963, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart67.property _
    (List.mem_of_getElem? (show keys67[3]? = some ⟨7, 113963, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target147 : VerifiedReplayKey :=
  ⟨⟨7, 113967, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart68.property _
    (List.mem_of_getElem? (show keys68[0]? = some ⟨7, 113967, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target148 : VerifiedReplayKey :=
  ⟨⟨7, 113967, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart68.property _
    (List.mem_of_getElem? (show keys68[1]? = some ⟨7, 113967, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target149 : VerifiedReplayKey :=
  ⟨⟨7, 113969, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart69.property _
    (List.mem_of_getElem? (show keys69[0]? = some ⟨7, 113969, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target150 : VerifiedReplayKey :=
  ⟨⟨7, 113969, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart69.property _
    (List.mem_of_getElem? (show keys69[1]? = some ⟨7, 113969, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target151 : VerifiedReplayKey :=
  ⟨⟨7, 113970, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart70.property _
    (List.mem_of_getElem? (show keys70[0]? = some ⟨7, 113970, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target152 : VerifiedReplayKey :=
  ⟨⟨7, 113970, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart70.property _
    (List.mem_of_getElem? (show keys70[1]? = some ⟨7, 113970, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target153 : VerifiedReplayKey :=
  ⟨⟨7, 113970, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart70.property _
    (List.mem_of_getElem? (show keys70[2]? = some ⟨7, 113970, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target154 : VerifiedReplayKey :=
  ⟨⟨7, 113970, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart70.property _
    (List.mem_of_getElem? (show keys70[3]? = some ⟨7, 113970, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target155 : VerifiedReplayKey :=
  ⟨⟨7, 113971, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart71.property _
    (List.mem_of_getElem? (show keys71[0]? = some ⟨7, 113971, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target156 : VerifiedReplayKey :=
  ⟨⟨7, 113971, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart71.property _
    (List.mem_of_getElem? (show keys71[1]? = some ⟨7, 113971, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target157 : VerifiedReplayKey :=
  ⟨⟨7, 113971, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart71.property _
    (List.mem_of_getElem? (show keys71[2]? = some ⟨7, 113971, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target158 : VerifiedReplayKey :=
  ⟨⟨7, 113971, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart71.property _
    (List.mem_of_getElem? (show keys71[3]? = some ⟨7, 113971, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target159 : VerifiedReplayKey :=
  ⟨⟨7, 113974, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart72.property _
    (List.mem_of_getElem? (show keys72[0]? = some ⟨7, 113974, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target160 : VerifiedReplayKey :=
  ⟨⟨7, 113974, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart72.property _
    (List.mem_of_getElem? (show keys72[1]? = some ⟨7, 113974, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target161 : VerifiedReplayKey :=
  ⟨⟨7, 113975, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart73.property _
    (List.mem_of_getElem? (show keys73[0]? = some ⟨7, 113975, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target162 : VerifiedReplayKey :=
  ⟨⟨7, 113975, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart73.property _
    (List.mem_of_getElem? (show keys73[1]? = some ⟨7, 113975, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target163 : VerifiedReplayKey :=
  ⟨⟨7, 113977, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart74.property _
    (List.mem_of_getElem? (show keys74[0]? = some ⟨7, 113977, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target164 : VerifiedReplayKey :=
  ⟨⟨7, 113977, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart74.property _
    (List.mem_of_getElem? (show keys74[1]? = some ⟨7, 113977, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target165 : VerifiedReplayKey :=
  ⟨⟨7, 113978, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart75.property _
    (List.mem_of_getElem? (show keys75[0]? = some ⟨7, 113978, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target166 : VerifiedReplayKey :=
  ⟨⟨7, 113978, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart75.property _
    (List.mem_of_getElem? (show keys75[1]? = some ⟨7, 113978, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target167 : VerifiedReplayKey :=
  ⟨⟨7, 113978, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart75.property _
    (List.mem_of_getElem? (show keys75[2]? = some ⟨7, 113978, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target168 : VerifiedReplayKey :=
  ⟨⟨7, 113978, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart75.property _
    (List.mem_of_getElem? (show keys75[3]? = some ⟨7, 113978, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target169 : VerifiedReplayKey :=
  ⟨⟨7, 113979, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart76.property _
    (List.mem_of_getElem? (show keys76[0]? = some ⟨7, 113979, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target170 : VerifiedReplayKey :=
  ⟨⟨7, 113979, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart76.property _
    (List.mem_of_getElem? (show keys76[1]? = some ⟨7, 113979, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target171 : VerifiedReplayKey :=
  ⟨⟨7, 113979, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart76.property _
    (List.mem_of_getElem? (show keys76[2]? = some ⟨7, 113979, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target172 : VerifiedReplayKey :=
  ⟨⟨7, 113979, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart76.property _
    (List.mem_of_getElem? (show keys76[3]? = some ⟨7, 113979, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target173 : VerifiedReplayKey :=
  ⟨⟨7, 113982, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart77.property _
    (List.mem_of_getElem? (show keys77[0]? = some ⟨7, 113982, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target174 : VerifiedReplayKey :=
  ⟨⟨7, 113982, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart77.property _
    (List.mem_of_getElem? (show keys77[1]? = some ⟨7, 113982, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target175 : VerifiedReplayKey :=
  ⟨⟨7, 113983, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart78.property _
    (List.mem_of_getElem? (show keys78[0]? = some ⟨7, 113983, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target176 : VerifiedReplayKey :=
  ⟨⟨7, 113983, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart78.property _
    (List.mem_of_getElem? (show keys78[1]? = some ⟨7, 113983, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 4 ⟨1780, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (23539) 67108864, #[(⟨6, 1780, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1780, 5, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39463, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 7, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113640, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113961, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target34, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove17), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove67), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove22), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove53), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove23), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove68), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove24), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove54), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove25), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove69), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove30), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove57), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove31), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove70), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove115), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove58), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove33), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove71), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove97), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove61), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove98), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove72), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove99), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove62), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove41), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove73), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove46), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove111), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove47), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove112), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove48), (target173, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove66), (target175, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove49)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex3 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 4 ⟨1780, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-1092133) 33554432, #[(⟨6, 1780, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1780, 5, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39532, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48112, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 7, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113640, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113969, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(target33, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove17), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove75), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove26), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove55), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove108), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove76), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove109), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove56), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove29), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove69), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove30), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove57), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove31), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove70), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove115), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove58), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove33), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove81), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove42), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove110), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove43), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove113), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove44), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove64), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove45), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove73), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove46), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove111), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove47), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove112), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove48), (target173, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove66), (target175, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove49)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex4 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 4 ⟨1780, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-2227319) 67108864, #[(⟨6, 1780, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1780, 5, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39664, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48689, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113961, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113969, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(target32, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove17), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove79), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove34), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove59), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove35), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove80), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove36), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove60), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove37), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove71), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove97), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove61), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove98), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove72), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove99), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove62), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove41), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove81), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove42), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove110), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove43), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove113), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove44), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove64), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove45), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove73), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove46), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove111), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove47), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove112), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove48), (target173, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove66), (target175, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove49)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex5 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (0, 2), #[0, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-1739685) 33554432, #[(⟨4, 31, 1, 1, #[0, 0, 1, 0]⟩, 1), (⟨4, 31, 1, 1, #[1, 0, 1, 0]⟩, -1), (⟨5, 63, 1, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 127, 1, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 2, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 3, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 511, 2, 2, #[0, 0, 0, 1, 0]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove125), (target4, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove117), (target6, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove138), (target14, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove142), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove120), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove143), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove139), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove144), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove124)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (0, 2), #[0, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-1334511) 33554432, #[(⟨4, 31, 1, 1, #[0, 0, 1, 0]⟩, 1), (⟨4, 31, 1, 1, #[0, 1, 1, 0]⟩, -1), (⟨5, 63, 4, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 127, 1, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 4, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 3, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 5, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 511, 2, 2, #[0, 0, 0, 1, 0]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove125), (target5, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove140), (target6, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove138), (target16, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove131), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove120), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove127), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove139), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove129), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove124)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (0, 2), #[0, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-562101) 67108864, #[(⟨4, 31, 1, 1, #[0, 0, 1, 0]⟩, 1), (⟨4, 31, 1, 1, #[0, 0, 2, 0]⟩, -1), (⟨5, 187, 0, 0, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 4, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 254, 1, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 495, 5, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 511, 2, 2, #[0, 0, 0, 1, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove125), (target11, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove130), (target14, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove142), (target16, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove131), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove120), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove128), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove144), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove129), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove124)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (0, 2), #[0, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-336317) 67108864, #[(⟨4, 31, 1, 1, #[0, 0, 1, 0]⟩, 1), (⟨4, 31, 1, 1, #[0, 0, 1, 1]⟩, -1), (⟨5, 187, 5, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 2, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 3, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 495, 5, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 511, 2, 2, #[0, 0, 0, 1, 0]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove125), (target13, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove126), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove143), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove127), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove139), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove128), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove144), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove129), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove124)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (149) 67108864, #[(⟨5, 187, 0, 0, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 187, 0, 0, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 1780, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6007, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5948, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(target7, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove0), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove82), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove132), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove84), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove100), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove86), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove101), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove88), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove102), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove9), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove10), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove11), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove12), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove13), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove14), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove15), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove16)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (-732253) 33554432, #[(⟨5, 187, 0, 0, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 187, 0, 0, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 695, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6007, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5875, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5879, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(target10, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove0), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove91), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove92), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove93), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove94), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove3), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove4), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove7), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove8), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove84), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove100), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove88), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove102), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove11), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove12), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove15), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove16)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (-200677) 67108864, #[(⟨5, 187, 0, 0, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 187, 0, 0, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 695, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6007, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5875, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5879, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target9, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove0), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove103), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove96), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove93), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove94), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove5), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove6), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove7), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove8), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove86), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove101), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove88), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove102), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove13), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove14), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove15), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove16)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (96805) 8388608, #[(⟨5, 187, 0, 0, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 187, 0, 0, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 635, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5911, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6007, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5879, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target12, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove0), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove137), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove92), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove96), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove94), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove2), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove4), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove6), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove8), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove132), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove100), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove101), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove102), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove10), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove12), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove14), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove16)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-1453789) 67108864, #[(⟨5, 187, 0, 0, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 187, 0, 0, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 758, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5948, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5875, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5879, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove0), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove1), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove2), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove3), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove4), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove5), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove6), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove7), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove8), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove9), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove10), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove11), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove12), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove13), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove14), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove15), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove16)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 4 ⟨1780, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (-3544591) 67108864, #[(⟨6, 1780, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1780, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6644, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48689, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113961, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113969, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(target38, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove17), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove18), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove19), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove20), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove21), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove22), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove23), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove24), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove25), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove26), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove27), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove109), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove29), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove30), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove31), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove32), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove33), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove34), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove35), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove36), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove37), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove97), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove98), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove99), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove41), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove141), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove43), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove44), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove45), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove46), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove47), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove48), (target176, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove49)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex0 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  replayPatternAt 4 ⟨1780, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (1079653) 33554432, #[(⟨6, 1780, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1780, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7861, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48112, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113640, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target37, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove17), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove51), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove19), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove52), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove21), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove53), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove23), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove54), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove25), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove55), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove27), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove56), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove29), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove57), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove31), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove58), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove33), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove59), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove35), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove104), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove37), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove61), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove98), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove62), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove41), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove63), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove43), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove64), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove45), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove65), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove47), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove66), (target176, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove49)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex1 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 4 ⟨1780, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (109151) 16777216, #[(⟨6, 1780, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1780, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6830, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7861, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48112, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113640, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(target36, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove17), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove105), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove20), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove52), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove21), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove68), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove24), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove54), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove25), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove76), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove109), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove56), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove29), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove70), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove32), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove58), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove33), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove80), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove36), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove104), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove37), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove72), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove99), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove62), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove41), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove78), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove44), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove64), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove45), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove74), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove48), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove66), (target176, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove49)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex2 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 4 ⟨1780, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-229177) 8388608, #[(⟨6, 1780, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1780, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39463, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113640, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113961, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target35, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove17), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove67), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove22), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove53), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove23), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove68), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove24), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove54), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove25), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove69), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove30), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove57), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove31), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove70), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove32), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove58), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove33), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove71), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove97), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove61), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove98), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove72), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove99), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove62), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove41), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove73), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove46), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove65), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove47), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove74), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove48), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove66), (target176, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove49)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex3 witnesses15 row15 = true := by
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 3 row15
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

end EN.Certificate.ReplayDegreeRows.Rows10288
