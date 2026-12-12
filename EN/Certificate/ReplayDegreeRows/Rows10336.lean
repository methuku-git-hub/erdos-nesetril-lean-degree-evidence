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

namespace EN.Certificate.ReplayDegreeRows.Rows10336

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys21 : List PatternKey := [⟨6, 5875, 0, 9, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK21 : sharedTargetsWithActionsOK (5875 : ActiveMask 4) ReplayCompact.Counts6.actions121 keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, sharedTargetsWithActionsOK_sound (5875 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions121 ReplayCompact.Counts6.actionsOK121 _ keysOK21⟩

def keys22 : List PatternKey := [⟨6, 5879, 0, 10, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK22 : sharedTargetsWithActionsOK (5879 : ActiveMask 4) ReplayCompact.Counts6.actions122 keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, sharedTargetsWithActionsOK_sound (5879 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions122 ReplayCompact.Counts6.actionsOK122 _ keysOK22⟩

def keys23 : List PatternKey := [⟨6, 5911, 1, 12, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK23 : sharedTargetsWithActionsOK (5911 : ActiveMask 4) ReplayCompact.Counts6.actions126 keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, sharedTargetsWithActionsOK_sound (5911 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions126 ReplayCompact.Counts6.actionsOK126 _ keysOK23⟩

def keys24 : List PatternKey := [⟨6, 5943, 1, 8, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 5943, 2, 10, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK24 : sharedTargetsWithActionsOK (5943 : ActiveMask 4) ReplayCompact.Counts6.actions129 keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, sharedTargetsWithActionsOK_sound (5943 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions129 ReplayCompact.Counts6.actionsOK129 _ keysOK24⟩

def keys25 : List PatternKey := [⟨6, 5948, 2, 10, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK25 : sharedTargetsWithActionsOK (5948 : ActiveMask 4) ReplayCompact.Counts6.actions130 keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, sharedTargetsWithActionsOK_sound (5948 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions130 ReplayCompact.Counts6.actionsOK130 _ keysOK25⟩

def keys26 : List PatternKey := [⟨6, 5949, 2, 10, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK26 : sharedTargetsWithActionsOK (5949 : ActiveMask 4) ReplayCompact.Counts6.actions131 keys26 = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, sharedTargetsWithActionsOK_sound (5949 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions131 ReplayCompact.Counts6.actionsOK131 _ keysOK26⟩

def keys27 : List PatternKey := [⟨6, 6007, 1, 8, #[0, 0, 0, 0, 1, 0]⟩]

theorem keysOK27 : sharedTargetsWithActionsOK (6007 : ActiveMask 4) ReplayCompact.Counts6.actions134 keys27 = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, sharedTargetsWithActionsOK_sound (6007 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions134 ReplayCompact.Counts6.actionsOK134 _ keysOK27⟩

def keys28 : List PatternKey := [⟨6, 6010, 1, 12, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6010, 3, 9, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK28 : sharedTargetsWithActionsOK (6010 : ActiveMask 4) ReplayCompact.Counts6.actions135 keys28 = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, sharedTargetsWithActionsOK_sound (6010 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions135 ReplayCompact.Counts6.actionsOK135 _ keysOK28⟩

def keys29 : List PatternKey := [⟨6, 6011, 1, 12, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6011, 3, 9, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK29 : sharedTargetsWithActionsOK (6011 : ActiveMask 4) ReplayCompact.Counts6.actions136 keys29 = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, sharedTargetsWithActionsOK_sound (6011 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions136 ReplayCompact.Counts6.actionsOK136 _ keysOK29⟩

def keys30 : List PatternKey := [⟨6, 6014, 5, 12, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK30 : sharedTargetsWithActionsOK (6014 : ActiveMask 4) ReplayCompact.Counts6.actions137 keys30 = true := by
  decide +kernel

def targetPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys30, sharedTargetsWithActionsOK_sound (6014 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions137 ReplayCompact.Counts6.actionsOK137 _ keysOK30⟩

def keys31 : List PatternKey := [⟨6, 6015, 5, 12, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK31 : sharedTargetsWithActionsOK (6015 : ActiveMask 4) ReplayCompact.Counts6.actions138 keys31 = true := by
  decide +kernel

def targetPart31 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys31, sharedTargetsWithActionsOK_sound (6015 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions138 ReplayCompact.Counts6.actionsOK138 _ keysOK31⟩

def keys32 : List PatternKey := [⟨7, 6644, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK32 : sharedTargetsOK_seven (6644 : ActiveMask 5) keys32 = true := by
  decide +kernel

def targetPart32 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys32, sharedTargetsOK_seven_sound (6644 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK32⟩

def keys33 : List PatternKey := [⟨7, 6830, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6830, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK33 : sharedTargetsOK_seven (6830 : ActiveMask 5) keys33 = true := by
  decide +kernel

def targetPart33 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys33, sharedTargetsOK_seven_sound (6830 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK33⟩

def keys34 : List PatternKey := [⟨7, 7156, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7156, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK34 : sharedTargetsOK_seven (7156 : ActiveMask 5) keys34 = true := by
  decide +kernel

def targetPart34 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys34, sharedTargetsOK_seven_sound (7156 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK34⟩

def keys35 : List PatternKey := [⟨7, 7861, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK35 : sharedTargetsOK_seven (7861 : ActiveMask 5) keys35 = true := by
  decide +kernel

def targetPart35 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys35, sharedTargetsOK_seven_sound (7861 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK35⟩

def keys36 : List PatternKey := [⟨7, 15340, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK36 : sharedTargetsOK_seven (15340 : ActiveMask 5) keys36 = true := by
  decide +kernel

def targetPart36 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys36, sharedTargetsOK_seven_sound (15340 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK36⟩

def keys37 : List PatternKey := [⟨7, 39463, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK37 : sharedTargetsOK_seven (39463 : ActiveMask 5) keys37 = true := by
  decide +kernel

def targetPart37 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys37, sharedTargetsOK_seven_sound (39463 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK37⟩

def keys38 : List PatternKey := [⟨7, 39532, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK38 : sharedTargetsOK_seven (39532 : ActiveMask 5) keys38 = true := by
  decide +kernel

def targetPart38 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys38, sharedTargetsOK_seven_sound (39532 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK38⟩

def keys39 : List PatternKey := [⟨7, 39664, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK39 : sharedTargetsOK_seven (39664 : ActiveMask 5) keys39 = true := by
  decide +kernel

def targetPart39 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys39, sharedTargetsOK_seven_sound (39664 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK39⟩

def keys40 : List PatternKey := [⟨7, 39665, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK40 : sharedTargetsOK_seven (39665 : ActiveMask 5) keys40 = true := by
  decide +kernel

def targetPart40 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys40, sharedTargetsOK_seven_sound (39665 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK40⟩

def keys41 : List PatternKey := [⟨7, 39672, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK41 : sharedTargetsOK_seven (39672 : ActiveMask 5) keys41 = true := by
  decide +kernel

def targetPart41 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys41, sharedTargetsOK_seven_sound (39672 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK41⟩

def keys42 : List PatternKey := [⟨7, 40502, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK42 : sharedTargetsOK_seven (40502 : ActiveMask 5) keys42 = true := by
  decide +kernel

def targetPart42 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys42, sharedTargetsOK_seven_sound (40502 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK42⟩

def keys43 : List PatternKey := [⟨7, 42221, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42221, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK43 : sharedTargetsOK_seven (42221 : ActiveMask 5) keys43 = true := by
  decide +kernel

def targetPart43 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys43, sharedTargetsOK_seven_sound (42221 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK43⟩

def keys44 : List PatternKey := [⟨7, 42414, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK44 : sharedTargetsOK_seven (42414 : ActiveMask 5) keys44 = true := by
  decide +kernel

def targetPart44 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys44, sharedTargetsOK_seven_sound (42414 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK44⟩

def keys45 : List PatternKey := [⟨7, 44008, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44008, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK45 : sharedTargetsOK_seven (44008 : ActiveMask 5) keys45 = true := by
  decide +kernel

def targetPart45 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys45, sharedTargetsOK_seven_sound (44008 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK45⟩

def keys46 : List PatternKey := [⟨7, 44012, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44012, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK46 : sharedTargetsOK_seven (44012 : ActiveMask 5) keys46 = true := by
  decide +kernel

def targetPart46 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys46, sharedTargetsOK_seven_sound (44012 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK46⟩

def keys47 : List PatternKey := [⟨7, 44024, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44024, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK47 : sharedTargetsOK_seven (44024 : ActiveMask 5) keys47 = true := by
  decide +kernel

def targetPart47 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys47, sharedTargetsOK_seven_sound (44024 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK47⟩

def keys48 : List PatternKey := [⟨7, 44342, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44342, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK48 : sharedTargetsOK_seven (44342 : ActiveMask 5) keys48 = true := by
  decide +kernel

def targetPart48 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys48, sharedTargetsOK_seven_sound (44342 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK48⟩

def keys49 : List PatternKey := [⟨7, 44461, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK49 : sharedTargetsOK_seven (44461 : ActiveMask 5) keys49 = true := by
  decide +kernel

def targetPart49 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys49, sharedTargetsOK_seven_sound (44461 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK49⟩

def keys50 : List PatternKey := [⟨7, 44857, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK50 : sharedTargetsOK_seven (44857 : ActiveMask 5) keys50 = true := by
  decide +kernel

def targetPart50 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys50, sharedTargetsOK_seven_sound (44857 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK50⟩

def keys51 : List PatternKey := [⟨7, 48049, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK51 : sharedTargetsOK_seven (48049 : ActiveMask 5) keys51 = true := by
  decide +kernel

def targetPart51 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys51, sharedTargetsOK_seven_sound (48049 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK51⟩

def keys52 : List PatternKey := [⟨7, 48108, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK52 : sharedTargetsOK_seven (48108 : ActiveMask 5) keys52 = true := by
  decide +kernel

def targetPart52 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys52, sharedTargetsOK_seven_sound (48108 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK52⟩

def keys53 : List PatternKey := [⟨7, 48112, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK53 : sharedTargetsOK_seven (48112 : ActiveMask 5) keys53 = true := by
  decide +kernel

def targetPart53 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys53, sharedTargetsOK_seven_sound (48112 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK53⟩

def keys54 : List PatternKey := [⟨7, 48116, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK54 : sharedTargetsOK_seven (48116 : ActiveMask 5) keys54 = true := by
  decide +kernel

def targetPart54 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys54, sharedTargetsOK_seven_sound (48116 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK54⟩

def keys55 : List PatternKey := [⟨7, 48560, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK55 : sharedTargetsOK_seven (48560 : ActiveMask 5) keys55 = true := by
  decide +kernel

def targetPart55 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys55, sharedTargetsOK_seven_sound (48560 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK55⟩

def keys56 : List PatternKey := [⟨7, 48689, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK56 : sharedTargetsOK_seven (48689 : ActiveMask 5) keys56 = true := by
  decide +kernel

def targetPart56 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys56, sharedTargetsOK_seven_sound (48689 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK56⟩

def keys57 : List PatternKey := [⟨7, 48693, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48693, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK57 : sharedTargetsOK_seven (48693 : ActiveMask 5) keys57 = true := by
  decide +kernel

def targetPart57 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys57, sharedTargetsOK_seven_sound (48693 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK57⟩

def keys58 : List PatternKey := [⟨7, 48694, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48694, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK58 : sharedTargetsOK_seven (48694 : ActiveMask 5) keys58 = true := by
  decide +kernel

def targetPart58 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys58, sharedTargetsOK_seven_sound (48694 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK58⟩

def keys59 : List PatternKey := [⟨7, 48700, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK59 : sharedTargetsOK_seven (48700 : ActiveMask 5) keys59 = true := by
  decide +kernel

def targetPart59 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys59, sharedTargetsOK_seven_sound (48700 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK59⟩

def keys60 : List PatternKey := [⟨7, 48821, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK60 : sharedTargetsOK_seven (48821 : ActiveMask 5) keys60 = true := by
  decide +kernel

def targetPart60 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys60, sharedTargetsOK_seven_sound (48821 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK60⟩

def keys61 : List PatternKey := [⟨7, 58997, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 58997, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK61 : sharedTargetsOK_seven (58997 : ActiveMask 5) keys61 = true := by
  decide +kernel

def targetPart61 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys61, sharedTargetsOK_seven_sound (58997 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK61⟩

def keys62 : List PatternKey := [⟨7, 111594, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111594, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK62 : sharedTargetsOK_seven (111594 : ActiveMask 5) keys62 = true := by
  decide +kernel

def targetPart62 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys62, sharedTargetsOK_seven_sound (111594 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK62⟩

def keys63 : List PatternKey := [⟨7, 111979, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK63 : sharedTargetsOK_seven (111979 : ActiveMask 5) keys63 = true := by
  decide +kernel

def targetPart63 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys63, sharedTargetsOK_seven_sound (111979 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK63⟩

def keys64 : List PatternKey := [⟨7, 113640, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK64 : sharedTargetsOK_seven (113640 : ActiveMask 5) keys64 = true := by
  decide +kernel

def targetPart64 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys64, sharedTargetsOK_seven_sound (113640 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK64⟩

def keys65 : List PatternKey := [⟨7, 113641, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK65 : sharedTargetsOK_seven (113641 : ActiveMask 5) keys65 = true := by
  decide +kernel

def targetPart65 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys65, sharedTargetsOK_seven_sound (113641 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK65⟩

def keys66 : List PatternKey := [⟨7, 113961, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK66 : sharedTargetsOK_seven (113961 : ActiveMask 5) keys66 = true := by
  decide +kernel

def targetPart66 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys66, sharedTargetsOK_seven_sound (113961 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK66⟩

def keys67 : List PatternKey := [⟨7, 113963, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113963, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK67 : sharedTargetsOK_seven (113963 : ActiveMask 5) keys67 = true := by
  decide +kernel

def targetPart67 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys67, sharedTargetsOK_seven_sound (113963 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK67⟩

def keys68 : List PatternKey := [⟨7, 113967, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK68 : sharedTargetsOK_seven (113967 : ActiveMask 5) keys68 = true := by
  decide +kernel

def targetPart68 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys68, sharedTargetsOK_seven_sound (113967 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK68⟩

def keys69 : List PatternKey := [⟨7, 113969, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK69 : sharedTargetsOK_seven (113969 : ActiveMask 5) keys69 = true := by
  decide +kernel

def targetPart69 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys69, sharedTargetsOK_seven_sound (113969 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK69⟩

def keys70 : List PatternKey := [⟨7, 113970, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113970, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK70 : sharedTargetsOK_seven (113970 : ActiveMask 5) keys70 = true := by
  decide +kernel

def targetPart70 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys70, sharedTargetsOK_seven_sound (113970 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK70⟩

def keys71 : List PatternKey := [⟨7, 113971, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113971, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK71 : sharedTargetsOK_seven (113971 : ActiveMask 5) keys71 = true := by
  decide +kernel

def targetPart71 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys71, sharedTargetsOK_seven_sound (113971 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK71⟩

def keys72 : List PatternKey := [⟨7, 113974, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK72 : sharedTargetsOK_seven (113974 : ActiveMask 5) keys72 = true := by
  decide +kernel

def targetPart72 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys72, sharedTargetsOK_seven_sound (113974 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK72⟩

def keys73 : List PatternKey := [⟨7, 113975, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK73 : sharedTargetsOK_seven (113975 : ActiveMask 5) keys73 = true := by
  decide +kernel

def targetPart73 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys73, sharedTargetsOK_seven_sound (113975 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK73⟩

def keys74 : List PatternKey := [⟨7, 113977, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK74 : sharedTargetsOK_seven (113977 : ActiveMask 5) keys74 = true := by
  decide +kernel

def targetPart74 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys74, sharedTargetsOK_seven_sound (113977 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK74⟩

def keys75 : List PatternKey := [⟨7, 113978, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113978, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK75 : sharedTargetsOK_seven (113978 : ActiveMask 5) keys75 = true := by
  decide +kernel

def targetPart75 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys75, sharedTargetsOK_seven_sound (113978 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK75⟩

def keys76 : List PatternKey := [⟨7, 113979, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113979, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK76 : sharedTargetsOK_seven (113979 : ActiveMask 5) keys76 = true := by
  decide +kernel

def targetPart76 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys76, sharedTargetsOK_seven_sound (113979 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK76⟩

def keys77 : List PatternKey := [⟨7, 113982, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK77 : sharedTargetsOK_seven (113982 : ActiveMask 5) keys77 = true := by
  decide +kernel

def targetPart77 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys77, sharedTargetsOK_seven_sound (113982 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK77⟩

def keys78 : List PatternKey := [⟨7, 113983, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK78 : sharedTargetsOK_seven (113983 : ActiveMask 5) keys78 = true := by
  decide +kernel

def targetPart78 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys78, sharedTargetsOK_seven_sound (113983 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK78⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨4, 31, 1, 1, #[1, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size4.keys31[72]? = some ⟨4, 31, 1, 1, #[1, 0, 0, 1]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨4, 31, 1, 4, #[0, 0, 0, 2]⟩, EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size4.keys31[136]? = some ⟨4, 31, 1, 4, #[0, 0, 0, 2]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨4, 31, 1, 4, #[0, 0, 1, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size4.keys31[138]? = some ⟨4, 31, 1, 4, #[0, 0, 1, 1]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨4, 31, 1, 4, #[0, 1, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size4.keys31[141]? = some ⟨4, 31, 1, 4, #[0, 1, 0, 1]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨4, 31, 1, 4, #[0, 1, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size4.keys31[143]? = some ⟨4, 31, 1, 4, #[0, 1, 1, 0]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨5, 63, 1, 1, #[0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys63[77]? = some ⟨5, 63, 1, 1, #[0, 0, 0, 1, 0]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨5, 63, 1, 5, #[0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys63[156]? = some ⟨5, 63, 1, 5, #[0, 0, 0, 1, 0]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨5, 63, 1, 5, #[0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys63[159]? = some ⟨5, 63, 1, 5, #[0, 0, 1, 0, 0]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨5, 127, 1, 1, #[0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys127_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys127[25]? = some ⟨5, 127, 1, 1, #[0, 0, 0, 0, 1]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨5, 127, 1, 5, #[0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys127_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys127[71]? = some ⟨5, 127, 1, 5, #[0, 0, 0, 1, 0]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨5, 187, 0, 7, #[0, 0, 0, 0, 2]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys187[102]? = some ⟨5, 187, 0, 7, #[0, 0, 0, 0, 2]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨5, 187, 0, 7, #[0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys187[103]? = some ⟨5, 187, 0, 7, #[0, 0, 0, 1, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨5, 187, 0, 7, #[0, 0, 0, 1, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys187[104]? = some ⟨5, 187, 0, 7, #[0, 0, 0, 1, 1]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨5, 187, 0, 7, #[0, 0, 1, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys187[107]? = some ⟨5, 187, 0, 7, #[0, 0, 1, 0, 1]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨5, 187, 0, 7, #[0, 1, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys187[111]? = some ⟨5, 187, 0, 7, #[0, 1, 0, 0, 1]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨5, 187, 0, 7, #[1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys187[115]? = some ⟨5, 187, 0, 7, #[1, 0, 0, 0, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨5, 187, 0, 7, #[1, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys187[116]? = some ⟨5, 187, 0, 7, #[1, 0, 0, 0, 1]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨5, 223, 0, 0, #[0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys223[3]? = some ⟨5, 223, 0, 0, #[0, 0, 0, 1, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨5, 223, 0, 7, #[0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys223[121]? = some ⟨5, 223, 0, 7, #[0, 0, 0, 1, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨5, 223, 0, 7, #[0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys223[128]? = some ⟨5, 223, 0, 7, #[0, 1, 0, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨5, 223, 2, 2, #[0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys223[149]? = some ⟨5, 223, 2, 2, #[0, 1, 0, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨5, 223, 2, 4, #[0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys223[176]? = some ⟨5, 223, 2, 4, #[0, 0, 0, 1, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨5, 223, 2, 4, #[0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys223[183]? = some ⟨5, 223, 2, 4, #[0, 1, 0, 0, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨5, 254, 1, 5, #[0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys254[81]? = some ⟨5, 254, 1, 5, #[0, 1, 0, 0, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨5, 255, 1, 1, #[0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys255[62]? = some ⟨5, 255, 1, 1, #[0, 0, 0, 0, 1]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨5, 255, 1, 6, #[0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys255[149]? = some ⟨5, 255, 1, 6, #[0, 0, 0, 0, 1]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨5, 255, 1, 6, #[0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys255[154]? = some ⟨5, 255, 1, 6, #[0, 0, 1, 0, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨5, 255, 3, 3, #[0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys255[193]? = some ⟨5, 255, 3, 3, #[0, 0, 0, 1, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨5, 495, 0, 0, #[0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys495[4]? = some ⟨5, 495, 0, 0, #[0, 0, 1, 0, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨5, 495, 0, 7, #[0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys495[68]? = some ⟨5, 495, 0, 7, #[0, 0, 1, 0, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨5, 495, 0, 7, #[0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys495[72]? = some ⟨5, 495, 0, 7, #[0, 1, 0, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨5, 511, 2, 2, #[0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys511[62]? = some ⟨5, 511, 2, 2, #[0, 0, 0, 0, 1]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨5, 511, 2, 6, #[0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys511[106]? = some ⟨5, 511, 2, 6, #[0, 0, 0, 0, 1]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨6, 635, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys635_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys635[31]? = some ⟨6, 635, 0, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨6, 695, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys695[44]? = some ⟨6, 695, 0, 9, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨6, 695, 2, 5, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys695[107]? = some ⟨6, 695, 2, 5, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨6, 758, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys758_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys758[26]? = some ⟨6, 758, 1, 6, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨6, 763, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys763[50]? = some ⟨6, 763, 0, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨6, 763, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys763[85]? = some ⟨6, 763, 1, 6, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨6, 766, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys766[35]? = some ⟨6, 766, 1, 6, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨6, 955, 1, 7, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys955[44]? = some ⟨6, 955, 1, 7, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨6, 1780, 6, 10, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1780[99]? = some ⟨6, 1780, 6, 10, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨6, 1780, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1780[100]? = some ⟨6, 1780, 6, 10, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨6, 1780, 6, 10, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1780[101]? = some ⟨6, 1780, 6, 10, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨6, 1780, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1780[102]? = some ⟨6, 1780, 6, 10, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨6, 1780, 6, 10, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1780[103]? = some ⟨6, 1780, 6, 10, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨6, 1780, 6, 10, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1780[104]? = some ⟨6, 1780, 6, 10, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨6, 1781, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1781[43]? = some ⟨6, 1781, 0, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨6, 1781, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1781[71]? = some ⟨6, 1781, 2, 5, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨6, 1783, 0, 10, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1783[56]? = some ⟨6, 1783, 0, 10, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨6, 1789, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1789[33]? = some ⟨6, 1789, 0, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨6, 1789, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1789[60]? = some ⟨6, 1789, 2, 5, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨6, 1885, 2, 8, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1885[88]? = some ⟨6, 1885, 2, 8, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨6, 1885, 4, 6, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1885[158]? = some ⟨6, 1885, 4, 6, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨6, 2013, 2, 8, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2013_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2013[59]? = some ⟨6, 2013, 2, 8, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨6, 5875, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[0]? = some ⟨6, 5875, 0, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨6, 5879, 0, 10, #[0, 0, 0, 0, 0, 1]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[0]? = some ⟨6, 5879, 0, 10, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨6, 5911, 1, 12, #[0, 0, 0, 0, 0, 1]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[0]? = some ⟨6, 5911, 1, 12, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨6, 5943, 1, 8, #[0, 0, 0, 0, 1, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[0]? = some ⟨6, 5943, 1, 8, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨6, 5943, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[1]? = some ⟨6, 5943, 2, 10, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨6, 5948, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[0]? = some ⟨6, 5948, 2, 10, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨6, 5949, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[0]? = some ⟨6, 5949, 2, 10, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨6, 6007, 1, 8, #[0, 0, 0, 0, 1, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[0]? = some ⟨6, 6007, 1, 8, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨6, 6010, 1, 12, #[0, 0, 0, 0, 0, 1]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[0]? = some ⟨6, 6010, 1, 12, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨6, 6010, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[1]? = some ⟨6, 6010, 3, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨6, 6011, 1, 12, #[0, 0, 0, 0, 0, 1]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[0]? = some ⟨6, 6011, 1, 12, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨6, 6011, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[1]? = some ⟨6, 6011, 3, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨6, 6014, 5, 12, #[0, 0, 0, 0, 0, 1]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[0]? = some ⟨6, 6014, 5, 12, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨6, 6015, 5, 12, #[0, 0, 0, 0, 0, 1]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[0]? = some ⟨6, 6015, 5, 12, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 6644, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[0]? = some ⟨7, 6644, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 6830, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[0]? = some ⟨7, 6830, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 6830, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[1]? = some ⟨7, 6830, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 7156, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[0]? = some ⟨7, 7156, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 7156, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[1]? = some ⟨7, 7156, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 7861, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[0]? = some ⟨7, 7861, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 15340, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[0]? = some ⟨7, 15340, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 39463, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[0]? = some ⟨7, 39463, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 39532, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[0]? = some ⟨7, 39532, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 39664, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[0]? = some ⟨7, 39664, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 39665, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[0]? = some ⟨7, 39665, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 39672, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[0]? = some ⟨7, 39672, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 40502, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[0]? = some ⟨7, 40502, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 42221, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[0]? = some ⟨7, 42221, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 42221, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[1]? = some ⟨7, 42221, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 42414, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[0]? = some ⟨7, 42414, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 44008, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[0]? = some ⟨7, 44008, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 44008, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[1]? = some ⟨7, 44008, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 44012, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[0]? = some ⟨7, 44012, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 44012, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[1]? = some ⟨7, 44012, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 44024, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[0]? = some ⟨7, 44024, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 44024, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[1]? = some ⟨7, 44024, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 44342, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[0]? = some ⟨7, 44342, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 44342, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[1]? = some ⟨7, 44342, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 44461, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _
    (List.mem_of_getElem? (show keys49[0]? = some ⟨7, 44461, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 44857, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[0]? = some ⟨7, 44857, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 48049, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _
    (List.mem_of_getElem? (show keys51[0]? = some ⟨7, 48049, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 48108, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart52.property _
    (List.mem_of_getElem? (show keys52[0]? = some ⟨7, 48108, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 48112, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart53.property _
    (List.mem_of_getElem? (show keys53[0]? = some ⟨7, 48112, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 48116, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart54.property _
    (List.mem_of_getElem? (show keys54[0]? = some ⟨7, 48116, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 48560, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart55.property _
    (List.mem_of_getElem? (show keys55[0]? = some ⟨7, 48560, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 48689, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart56.property _
    (List.mem_of_getElem? (show keys56[0]? = some ⟨7, 48689, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 48693, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart57.property _
    (List.mem_of_getElem? (show keys57[0]? = some ⟨7, 48693, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 48693, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart57.property _
    (List.mem_of_getElem? (show keys57[1]? = some ⟨7, 48693, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 48694, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart58.property _
    (List.mem_of_getElem? (show keys58[0]? = some ⟨7, 48694, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 48694, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart58.property _
    (List.mem_of_getElem? (show keys58[1]? = some ⟨7, 48694, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 48700, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart59.property _
    (List.mem_of_getElem? (show keys59[0]? = some ⟨7, 48700, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 48821, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart60.property _
    (List.mem_of_getElem? (show keys60[0]? = some ⟨7, 48821, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 58997, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart61.property _
    (List.mem_of_getElem? (show keys61[0]? = some ⟨7, 58997, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 58997, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart61.property _
    (List.mem_of_getElem? (show keys61[1]? = some ⟨7, 58997, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 111594, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart62.property _
    (List.mem_of_getElem? (show keys62[0]? = some ⟨7, 111594, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨7, 111594, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart62.property _
    (List.mem_of_getElem? (show keys62[1]? = some ⟨7, 111594, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target111 : VerifiedReplayKey :=
  ⟨⟨7, 111979, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart63.property _
    (List.mem_of_getElem? (show keys63[0]? = some ⟨7, 111979, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target112 : VerifiedReplayKey :=
  ⟨⟨7, 113640, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart64.property _
    (List.mem_of_getElem? (show keys64[0]? = some ⟨7, 113640, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target113 : VerifiedReplayKey :=
  ⟨⟨7, 113641, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart65.property _
    (List.mem_of_getElem? (show keys65[0]? = some ⟨7, 113641, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target114 : VerifiedReplayKey :=
  ⟨⟨7, 113961, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart66.property _
    (List.mem_of_getElem? (show keys66[0]? = some ⟨7, 113961, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target115 : VerifiedReplayKey :=
  ⟨⟨7, 113963, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart67.property _
    (List.mem_of_getElem? (show keys67[0]? = some ⟨7, 113963, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target116 : VerifiedReplayKey :=
  ⟨⟨7, 113963, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart67.property _
    (List.mem_of_getElem? (show keys67[1]? = some ⟨7, 113963, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target117 : VerifiedReplayKey :=
  ⟨⟨7, 113967, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart68.property _
    (List.mem_of_getElem? (show keys68[0]? = some ⟨7, 113967, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target118 : VerifiedReplayKey :=
  ⟨⟨7, 113969, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart69.property _
    (List.mem_of_getElem? (show keys69[0]? = some ⟨7, 113969, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target119 : VerifiedReplayKey :=
  ⟨⟨7, 113970, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart70.property _
    (List.mem_of_getElem? (show keys70[0]? = some ⟨7, 113970, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target120 : VerifiedReplayKey :=
  ⟨⟨7, 113970, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart70.property _
    (List.mem_of_getElem? (show keys70[1]? = some ⟨7, 113970, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target121 : VerifiedReplayKey :=
  ⟨⟨7, 113971, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart71.property _
    (List.mem_of_getElem? (show keys71[0]? = some ⟨7, 113971, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target122 : VerifiedReplayKey :=
  ⟨⟨7, 113971, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart71.property _
    (List.mem_of_getElem? (show keys71[1]? = some ⟨7, 113971, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target123 : VerifiedReplayKey :=
  ⟨⟨7, 113974, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart72.property _
    (List.mem_of_getElem? (show keys72[0]? = some ⟨7, 113974, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target124 : VerifiedReplayKey :=
  ⟨⟨7, 113975, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart73.property _
    (List.mem_of_getElem? (show keys73[0]? = some ⟨7, 113975, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target125 : VerifiedReplayKey :=
  ⟨⟨7, 113977, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart74.property _
    (List.mem_of_getElem? (show keys74[0]? = some ⟨7, 113977, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target126 : VerifiedReplayKey :=
  ⟨⟨7, 113978, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart75.property _
    (List.mem_of_getElem? (show keys75[0]? = some ⟨7, 113978, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target127 : VerifiedReplayKey :=
  ⟨⟨7, 113978, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart75.property _
    (List.mem_of_getElem? (show keys75[1]? = some ⟨7, 113978, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target128 : VerifiedReplayKey :=
  ⟨⟨7, 113979, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart76.property _
    (List.mem_of_getElem? (show keys76[0]? = some ⟨7, 113979, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target129 : VerifiedReplayKey :=
  ⟨⟨7, 113979, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart76.property _
    (List.mem_of_getElem? (show keys76[1]? = some ⟨7, 113979, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target130 : VerifiedReplayKey :=
  ⟨⟨7, 113982, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart77.property _
    (List.mem_of_getElem? (show keys77[0]? = some ⟨7, 113982, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target131 : VerifiedReplayKey :=
  ⟨⟨7, 113983, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart78.property _
    (List.mem_of_getElem? (show keys78[0]? = some ⟨7, 113983, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (1, 3), #[0, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-31037677) 67108864, #[(⟨4, 31, 1, 4, #[0, 0, 0, 1]⟩, 1), (⟨4, 31, 1, 4, #[0, 1, 0, 1]⟩, -1), (⟨5, 63, 1, 5, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 127, 1, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 0, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 6, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 2, 4, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 0, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 511, 2, 6, #[0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove125), (target7, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove148), (target9, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove138), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove145), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove120), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove147), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove149), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove150), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove124)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (1, 3), #[0, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (1950911) 33554432, #[(⟨4, 31, 1, 4, #[0, 0, 0, 1]⟩, 1), (⟨4, 31, 1, 4, #[0, 1, 1, 0]⟩, -1), (⟨5, 63, 1, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 127, 1, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 2, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 6, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 0, 7, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 511, 2, 6, #[0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove151), (target6, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove117), (target9, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove138), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove142), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove120), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove143), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove149), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove144), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove124)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (1, 3), #[0, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-15969201) 67108864, #[(⟨4, 31, 1, 4, #[0, 0, 0, 1]⟩, 1), (⟨4, 31, 1, 4, #[0, 0, 0, 2]⟩, -1), (⟨5, 187, 0, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 6, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 254, 1, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 7, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 511, 2, 6, #[0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove125), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove152), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove143), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove147), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove149), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove128), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove144), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove150), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove124)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (1, 3), #[0, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-1290765) 67108864, #[(⟨4, 31, 1, 4, #[0, 0, 0, 1]⟩, 1), (⟨4, 31, 1, 4, #[0, 0, 1, 1]⟩, -1), (⟨5, 187, 0, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 2, 4, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 0, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 7, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 511, 2, 6, #[0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove125), (target11, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove130), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove142), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove145), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove120), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove128), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove144), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove150), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove124)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-1956129) 33554432, #[(⟨5, 187, 0, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 187, 0, 7, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 1780, 6, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 1, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6007, 1, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5948, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 1, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 5, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 1, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 5, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target10, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove0), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove82), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove132), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove84), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove85), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove86), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove101), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove88), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove89), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove9), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove10), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove11), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove12), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove13), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove14), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove15), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove16)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-986415) 67108864, #[(⟨5, 187, 0, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 187, 0, 7, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 695, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 2, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 2, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 1, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 0, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6007, 1, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 1, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5875, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 5, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 1, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5879, 0, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 5, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target14, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove0), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove91), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove92), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove93), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove94), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove3), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove4), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove7), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove8), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove84), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove85), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove88), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove89), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove11), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove12), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove15), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove16)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-3000305) 67108864, #[(⟨5, 187, 0, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 187, 0, 7, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 695, 2, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 4, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 2, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 0, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6007, 1, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5875, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 5, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5879, 0, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 5, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(target13, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove0), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove103), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove96), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove93), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove94), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove5), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove6), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove7), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove8), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove86), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove101), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove88), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove89), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove13), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove14), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove15), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove16)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (-1619379) 67108864, #[(⟨5, 187, 0, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 187, 0, 7, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 635, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5911, 1, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 1, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 0, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6007, 1, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 766, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 1, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5879, 0, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 5, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(target16, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove0), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove137), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove92), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove96), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove94), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove2), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove4), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove6), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove8), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove132), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove85), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove101), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove89), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove10), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove12), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove14), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove16)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (-1688549) 67108864, #[(⟨5, 187, 0, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 187, 0, 7, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 758, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5948, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 1, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5875, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 5, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 1, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5879, 0, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 5, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(target12, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove0), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove1), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove2), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove3), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove4), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove5), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove6), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove7), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove8), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove9), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove10), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove11), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove12), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove13), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove14), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove15), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove16)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  replayPatternAt 4 ⟨1780, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (-454047) 4194304, #[(⟨6, 1780, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1780, 6, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6644, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48689, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113961, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113969, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target46, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove17), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove18), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove19), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove20), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove21), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove22), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove23), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove24), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove25), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove153), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove27), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove28), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove154), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove30), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove31), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove32), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove33), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove34), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove35), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove36), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove37), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove97), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove98), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove99), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove41), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove155), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove43), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove44), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove45), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove46), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove47), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove48), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove49)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex0 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 4 ⟨1780, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-1067869) 67108864, #[(⟨6, 1780, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1780, 6, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7861, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48112, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113640, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target45, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove17), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove51), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove19), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove52), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove21), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove53), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove23), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove54), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove25), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove55), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove27), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove156), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove154), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove57), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove31), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove58), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove33), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove59), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove35), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove104), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove37), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove61), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove98), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove62), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove41), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove63), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove43), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove64), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove45), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove65), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove47), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove66), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove49)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex1 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 4 ⟨1780, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-1104135) 67108864, #[(⟨6, 1780, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1780, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6830, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7861, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48112, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113640, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target44, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove17), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove105), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove20), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove52), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove21), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove68), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove24), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove54), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove25), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove76), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove28), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove156), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove154), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove70), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove32), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove58), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove33), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove80), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove36), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove104), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove37), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove72), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove99), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove62), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove41), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove78), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove44), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove64), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove45), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove74), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove48), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove66), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove49)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex2 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 4 ⟨1780, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (150973) 16777216, #[(⟨6, 1780, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1780, 6, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39463, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113640, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113961, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(target43, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove17), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove67), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove22), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove53), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove23), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove68), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove24), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove54), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove25), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove69), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove30), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove57), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove31), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove70), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove32), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove58), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove33), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove71), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove97), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove61), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove98), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove72), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove99), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove62), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove41), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove73), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove46), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove65), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove47), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove74), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove48), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove66), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove49)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex3 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  replayPatternAt 4 ⟨1780, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-10614021) 67108864, #[(⟨6, 1780, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1780, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39532, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48112, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113640, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113969, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target42, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove17), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove157), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove153), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove55), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove27), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove76), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove28), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove156), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove154), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove69), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove30), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove57), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove31), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove70), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove32), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove58), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove33), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove77), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove155), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove63), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove43), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove78), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove44), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove64), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove45), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove73), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove46), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove65), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove47), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove74), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove48), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove66), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove49)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex4 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 4 ⟨1780, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (-1729775) 16777216, #[(⟨6, 1780, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1780, 6, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39664, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48689, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113961, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113969, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(target41, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove17), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove79), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove34), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove59), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove35), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove80), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove36), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove104), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove37), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove71), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove97), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove61), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove98), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove72), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove99), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove62), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove41), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove77), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove155), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove63), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove43), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove78), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove44), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove64), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove45), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove73), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove46), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove65), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove47), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove74), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove48), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove66), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove49)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex5 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (0, 2), #[0, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-64329) 33554432, #[(⟨4, 31, 1, 1, #[0, 0, 0, 1]⟩, 1), (⟨4, 31, 1, 1, #[1, 0, 0, 1]⟩, -1), (⟨5, 63, 1, 1, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 127, 1, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 2, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 3, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 0, 0, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 0, 0, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 511, 2, 2, #[0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove125), (target5, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove117), (target8, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove118), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove142), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove120), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove143), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove122), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove144), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove124)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses15 row15 = true := by
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 0 row15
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

end EN.Certificate.ReplayDegreeRows.Rows10336
