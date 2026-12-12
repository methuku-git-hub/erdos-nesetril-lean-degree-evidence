module

public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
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
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780
public import EN.Certificate.ReplayPreparedTargets

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows10208

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys13 : List PatternKey := [⟨6, 5875, 4, 6, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK13 : sharedTargetsWithActionsOK (5875 : ActiveMask 4) ReplayCompact.Counts6.actions121 keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, sharedTargetsWithActionsOK_sound (5875 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions121 ReplayCompact.Counts6.actionsOK121 _ keysOK13⟩

def keys14 : List PatternKey := [⟨6, 5879, 4, 7, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK14 : sharedTargetsWithActionsOK (5879 : ActiveMask 4) ReplayCompact.Counts6.actions122 keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, sharedTargetsWithActionsOK_sound (5879 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions122 ReplayCompact.Counts6.actionsOK122 _ keysOK14⟩

def keys15 : List PatternKey := [⟨6, 5911, 0, 10, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK15 : sharedTargetsWithActionsOK (5911 : ActiveMask 4) ReplayCompact.Counts6.actions126 keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, sharedTargetsWithActionsOK_sound (5911 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions126 ReplayCompact.Counts6.actionsOK126 _ keysOK15⟩

def keys16 : List PatternKey := [⟨6, 5943, 4, 10, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 5943, 4, 12, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK16 : sharedTargetsWithActionsOK (5943 : ActiveMask 4) ReplayCompact.Counts6.actions129 keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, sharedTargetsWithActionsOK_sound (5943 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions129 ReplayCompact.Counts6.actionsOK129 _ keysOK16⟩

def keys17 : List PatternKey := [⟨6, 5948, 2, 5, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK17 : sharedTargetsWithActionsOK (5948 : ActiveMask 4) ReplayCompact.Counts6.actions130 keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, sharedTargetsWithActionsOK_sound (5948 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions130 ReplayCompact.Counts6.actionsOK130 _ keysOK17⟩

def keys18 : List PatternKey := [⟨6, 5949, 4, 9, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK18 : sharedTargetsWithActionsOK (5949 : ActiveMask 4) ReplayCompact.Counts6.actions131 keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, sharedTargetsWithActionsOK_sound (5949 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions131 ReplayCompact.Counts6.actionsOK131 _ keysOK18⟩

def keys19 : List PatternKey := [⟨6, 6007, 4, 10, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK19 : sharedTargetsWithActionsOK (6007 : ActiveMask 4) ReplayCompact.Counts6.actions134 keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, sharedTargetsWithActionsOK_sound (6007 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions134 ReplayCompact.Counts6.actionsOK134 _ keysOK19⟩

def keys20 : List PatternKey := [⟨6, 6010, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6010, 4, 12, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK20 : sharedTargetsWithActionsOK (6010 : ActiveMask 4) ReplayCompact.Counts6.actions135 keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, sharedTargetsWithActionsOK_sound (6010 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions135 ReplayCompact.Counts6.actionsOK135 _ keysOK20⟩

def keys21 : List PatternKey := [⟨6, 6011, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6011, 4, 12, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK21 : sharedTargetsWithActionsOK (6011 : ActiveMask 4) ReplayCompact.Counts6.actions136 keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, sharedTargetsWithActionsOK_sound (6011 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions136 ReplayCompact.Counts6.actionsOK136 _ keysOK21⟩

def keys22 : List PatternKey := [⟨6, 6014, 8, 10, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK22 : sharedTargetsWithActionsOK (6014 : ActiveMask 4) ReplayCompact.Counts6.actions137 keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, sharedTargetsWithActionsOK_sound (6014 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions137 ReplayCompact.Counts6.actionsOK137 _ keysOK22⟩

def keys23 : List PatternKey := [⟨6, 6015, 8, 10, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK23 : sharedTargetsWithActionsOK (6015 : ActiveMask 4) ReplayCompact.Counts6.actions138 keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, sharedTargetsWithActionsOK_sound (6015 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions138 ReplayCompact.Counts6.actionsOK138 _ keysOK23⟩

def keys24 : List PatternKey := [⟨7, 6644, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6644, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK24 : sharedTargetsOK_seven (6644 : ActiveMask 5) keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, sharedTargetsOK_seven_sound (6644 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK24⟩

def keys25 : List PatternKey := [⟨7, 6830, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6830, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6830, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK25 : sharedTargetsOK_seven (6830 : ActiveMask 5) keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, sharedTargetsOK_seven_sound (6830 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK25⟩

def keys26 : List PatternKey := [⟨7, 7156, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7156, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7156, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK26 : sharedTargetsOK_seven (7156 : ActiveMask 5) keys26 = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, sharedTargetsOK_seven_sound (7156 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK26⟩

def keys27 : List PatternKey := [⟨7, 7861, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7861, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK27 : sharedTargetsOK_seven (7861 : ActiveMask 5) keys27 = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, sharedTargetsOK_seven_sound (7861 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK27⟩

def keys28 : List PatternKey := [⟨7, 15340, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15340, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK28 : sharedTargetsOK_seven (15340 : ActiveMask 5) keys28 = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, sharedTargetsOK_seven_sound (15340 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK28⟩

def keys29 : List PatternKey := [⟨7, 39463, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39463, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK29 : sharedTargetsOK_seven (39463 : ActiveMask 5) keys29 = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, sharedTargetsOK_seven_sound (39463 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK29⟩

def keys30 : List PatternKey := [⟨7, 39532, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39532, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK30 : sharedTargetsOK_seven (39532 : ActiveMask 5) keys30 = true := by
  decide +kernel

def targetPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys30, sharedTargetsOK_seven_sound (39532 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK30⟩

def keys31 : List PatternKey := [⟨7, 39664, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39664, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK31 : sharedTargetsOK_seven (39664 : ActiveMask 5) keys31 = true := by
  decide +kernel

def targetPart31 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys31, sharedTargetsOK_seven_sound (39664 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK31⟩

def keys32 : List PatternKey := [⟨7, 39665, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39665, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39665, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK32 : sharedTargetsOK_seven (39665 : ActiveMask 5) keys32 = true := by
  decide +kernel

def targetPart32 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys32, sharedTargetsOK_seven_sound (39665 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK32⟩

def keys33 : List PatternKey := [⟨7, 39672, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39672, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39672, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK33 : sharedTargetsOK_seven (39672 : ActiveMask 5) keys33 = true := by
  decide +kernel

def targetPart33 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys33, sharedTargetsOK_seven_sound (39672 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK33⟩

def keys34 : List PatternKey := [⟨7, 40502, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40502, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK34 : sharedTargetsOK_seven (40502 : ActiveMask 5) keys34 = true := by
  decide +kernel

def targetPart34 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys34, sharedTargetsOK_seven_sound (40502 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK34⟩

def keys35 : List PatternKey := [⟨7, 42221, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42221, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42221, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42221, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42221, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK35 : sharedTargetsOK_seven (42221 : ActiveMask 5) keys35 = true := by
  decide +kernel

def targetPart35 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys35, sharedTargetsOK_seven_sound (42221 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK35⟩

def keys36 : List PatternKey := [⟨7, 42414, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42414, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK36 : sharedTargetsOK_seven (42414 : ActiveMask 5) keys36 = true := by
  decide +kernel

def targetPart36 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys36, sharedTargetsOK_seven_sound (42414 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK36⟩

def keys37 : List PatternKey := [⟨7, 44008, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44008, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44008, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44008, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44008, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK37 : sharedTargetsOK_seven (44008 : ActiveMask 5) keys37 = true := by
  decide +kernel

def targetPart37 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys37, sharedTargetsOK_seven_sound (44008 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK37⟩

def keys38 : List PatternKey := [⟨7, 44012, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44012, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44012, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44012, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44012, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK38 : sharedTargetsOK_seven (44012 : ActiveMask 5) keys38 = true := by
  decide +kernel

def targetPart38 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys38, sharedTargetsOK_seven_sound (44012 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK38⟩

def keys39 : List PatternKey := [⟨7, 44024, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44024, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44024, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44024, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44024, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK39 : sharedTargetsOK_seven (44024 : ActiveMask 5) keys39 = true := by
  decide +kernel

def targetPart39 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys39, sharedTargetsOK_seven_sound (44024 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK39⟩

def keys40 : List PatternKey := [⟨7, 44342, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44342, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44342, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44342, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44342, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK40 : sharedTargetsOK_seven (44342 : ActiveMask 5) keys40 = true := by
  decide +kernel

def targetPart40 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys40, sharedTargetsOK_seven_sound (44342 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK40⟩

def keys41 : List PatternKey := [⟨7, 44461, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44461, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44461, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK41 : sharedTargetsOK_seven (44461 : ActiveMask 5) keys41 = true := by
  decide +kernel

def targetPart41 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys41, sharedTargetsOK_seven_sound (44461 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK41⟩

def keys42 : List PatternKey := [⟨7, 44857, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44857, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44857, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK42 : sharedTargetsOK_seven (44857 : ActiveMask 5) keys42 = true := by
  decide +kernel

def targetPart42 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys42, sharedTargetsOK_seven_sound (44857 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK42⟩

def keys43 : List PatternKey := [⟨7, 48049, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48049, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48049, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK43 : sharedTargetsOK_seven (48049 : ActiveMask 5) keys43 = true := by
  decide +kernel

def targetPart43 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys43, sharedTargetsOK_seven_sound (48049 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK43⟩

def keys44 : List PatternKey := [⟨7, 48108, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48108, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48108, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK44 : sharedTargetsOK_seven (48108 : ActiveMask 5) keys44 = true := by
  decide +kernel

def targetPart44 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys44, sharedTargetsOK_seven_sound (48108 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK44⟩

def keys45 : List PatternKey := [⟨7, 48112, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48112, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48112, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK45 : sharedTargetsOK_seven (48112 : ActiveMask 5) keys45 = true := by
  decide +kernel

def targetPart45 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys45, sharedTargetsOK_seven_sound (48112 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK45⟩

def keys46 : List PatternKey := [⟨7, 48116, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48116, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48116, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK46 : sharedTargetsOK_seven (48116 : ActiveMask 5) keys46 = true := by
  decide +kernel

def targetPart46 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys46, sharedTargetsOK_seven_sound (48116 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK46⟩

def keys47 : List PatternKey := [⟨7, 48560, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48560, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK47 : sharedTargetsOK_seven (48560 : ActiveMask 5) keys47 = true := by
  decide +kernel

def targetPart47 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys47, sharedTargetsOK_seven_sound (48560 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK47⟩

def keys48 : List PatternKey := [⟨7, 48689, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48689, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48689, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK48 : sharedTargetsOK_seven (48689 : ActiveMask 5) keys48 = true := by
  decide +kernel

def targetPart48 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys48, sharedTargetsOK_seven_sound (48689 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK48⟩

def keys49 : List PatternKey := [⟨7, 48693, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48693, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48693, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48693, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48693, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK49 : sharedTargetsOK_seven (48693 : ActiveMask 5) keys49 = true := by
  decide +kernel

def targetPart49 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys49, sharedTargetsOK_seven_sound (48693 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK49⟩

def keys50 : List PatternKey := [⟨7, 48694, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48694, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48694, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48694, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48694, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK50 : sharedTargetsOK_seven (48694 : ActiveMask 5) keys50 = true := by
  decide +kernel

def targetPart50 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys50, sharedTargetsOK_seven_sound (48694 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK50⟩

def keys51 : List PatternKey := [⟨7, 48700, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48700, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK51 : sharedTargetsOK_seven (48700 : ActiveMask 5) keys51 = true := by
  decide +kernel

def targetPart51 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys51, sharedTargetsOK_seven_sound (48700 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK51⟩

def keys52 : List PatternKey := [⟨7, 48821, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48821, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48821, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK52 : sharedTargetsOK_seven (48821 : ActiveMask 5) keys52 = true := by
  decide +kernel

def targetPart52 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys52, sharedTargetsOK_seven_sound (48821 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK52⟩

def keys53 : List PatternKey := [⟨7, 58997, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 58997, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 58997, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 58997, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 58997, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK53 : sharedTargetsOK_seven (58997 : ActiveMask 5) keys53 = true := by
  decide +kernel

def targetPart53 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys53, sharedTargetsOK_seven_sound (58997 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK53⟩

def keys54 : List PatternKey := [⟨7, 111594, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111594, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111594, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111594, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111594, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK54 : sharedTargetsOK_seven (111594 : ActiveMask 5) keys54 = true := by
  decide +kernel

def targetPart54 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys54, sharedTargetsOK_seven_sound (111594 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK54⟩

def keys55 : List PatternKey := [⟨7, 111979, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111979, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111979, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK55 : sharedTargetsOK_seven (111979 : ActiveMask 5) keys55 = true := by
  decide +kernel

def targetPart55 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys55, sharedTargetsOK_seven_sound (111979 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK55⟩

def keys56 : List PatternKey := [⟨7, 113640, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113640, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113640, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK56 : sharedTargetsOK_seven (113640 : ActiveMask 5) keys56 = true := by
  decide +kernel

def targetPart56 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys56, sharedTargetsOK_seven_sound (113640 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK56⟩

def keys57 : List PatternKey := [⟨7, 113641, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113641, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113641, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK57 : sharedTargetsOK_seven (113641 : ActiveMask 5) keys57 = true := by
  decide +kernel

def targetPart57 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys57, sharedTargetsOK_seven_sound (113641 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK57⟩

def keys58 : List PatternKey := [⟨7, 113961, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113961, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113961, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK58 : sharedTargetsOK_seven (113961 : ActiveMask 5) keys58 = true := by
  decide +kernel

def targetPart58 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys58, sharedTargetsOK_seven_sound (113961 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK58⟩

def keys59 : List PatternKey := [⟨7, 113963, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113963, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113963, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113963, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113963, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK59 : sharedTargetsOK_seven (113963 : ActiveMask 5) keys59 = true := by
  decide +kernel

def targetPart59 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys59, sharedTargetsOK_seven_sound (113963 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK59⟩

def keys60 : List PatternKey := [⟨7, 113967, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113967, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113967, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK60 : sharedTargetsOK_seven (113967 : ActiveMask 5) keys60 = true := by
  decide +kernel

def targetPart60 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys60, sharedTargetsOK_seven_sound (113967 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK60⟩

def keys61 : List PatternKey := [⟨7, 113969, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113969, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113969, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK61 : sharedTargetsOK_seven (113969 : ActiveMask 5) keys61 = true := by
  decide +kernel

def targetPart61 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys61, sharedTargetsOK_seven_sound (113969 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK61⟩

def keys62 : List PatternKey := [⟨7, 113970, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113970, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113970, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113970, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113970, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK62 : sharedTargetsOK_seven (113970 : ActiveMask 5) keys62 = true := by
  decide +kernel

def targetPart62 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys62, sharedTargetsOK_seven_sound (113970 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK62⟩

def keys63 : List PatternKey := [⟨7, 113971, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113971, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113971, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113971, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113971, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK63 : sharedTargetsOK_seven (113971 : ActiveMask 5) keys63 = true := by
  decide +kernel

def targetPart63 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys63, sharedTargetsOK_seven_sound (113971 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK63⟩

def keys64 : List PatternKey := [⟨7, 113974, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113974, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113974, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK64 : sharedTargetsOK_seven (113974 : ActiveMask 5) keys64 = true := by
  decide +kernel

def targetPart64 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys64, sharedTargetsOK_seven_sound (113974 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK64⟩

def keys65 : List PatternKey := [⟨7, 113975, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113975, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113975, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK65 : sharedTargetsOK_seven (113975 : ActiveMask 5) keys65 = true := by
  decide +kernel

def targetPart65 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys65, sharedTargetsOK_seven_sound (113975 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK65⟩

def keys66 : List PatternKey := [⟨7, 113977, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113977, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113977, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK66 : sharedTargetsOK_seven (113977 : ActiveMask 5) keys66 = true := by
  decide +kernel

def targetPart66 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys66, sharedTargetsOK_seven_sound (113977 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK66⟩

def keys67 : List PatternKey := [⟨7, 113978, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113978, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113978, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113978, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113978, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK67 : sharedTargetsOK_seven (113978 : ActiveMask 5) keys67 = true := by
  decide +kernel

def targetPart67 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys67, sharedTargetsOK_seven_sound (113978 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK67⟩

def keys68 : List PatternKey := [⟨7, 113979, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113979, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113979, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113979, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113979, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK68 : sharedTargetsOK_seven (113979 : ActiveMask 5) keys68 = true := by
  decide +kernel

def targetPart68 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys68, sharedTargetsOK_seven_sound (113979 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK68⟩

def keys69 : List PatternKey := [⟨7, 113982, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113982, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113982, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK69 : sharedTargetsOK_seven (113982 : ActiveMask 5) keys69 = true := by
  decide +kernel

def targetPart69 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys69, sharedTargetsOK_seven_sound (113982 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK69⟩

def keys70 : List PatternKey := [⟨7, 113983, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113983, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113983, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK70 : sharedTargetsOK_seven (113983 : ActiveMask 5) keys70 = true := by
  decide +kernel

def targetPart70 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys70, sharedTargetsOK_seven_sound (113983 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK70⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨5, 187, 3, 5, #[0, 0, 0, 0, 2]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys187[155]? = some ⟨5, 187, 3, 5, #[0, 0, 0, 0, 2]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨5, 187, 3, 5, #[0, 0, 0, 1, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys187[157]? = some ⟨5, 187, 3, 5, #[0, 0, 0, 1, 1]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨5, 187, 3, 5, #[0, 0, 1, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys187[160]? = some ⟨5, 187, 3, 5, #[0, 0, 1, 0, 1]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨5, 187, 3, 5, #[0, 1, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys187[164]? = some ⟨5, 187, 3, 5, #[0, 1, 0, 0, 1]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨5, 187, 3, 5, #[1, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys187[169]? = some ⟨5, 187, 3, 5, #[1, 0, 0, 0, 1]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨6, 635, 3, 6, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys635_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys635[55]? = some ⟨6, 635, 3, 6, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨6, 695, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys695[114]? = some ⟨6, 695, 2, 7, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨6, 695, 7, 9, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys695[184]? = some ⟨6, 695, 7, 9, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨6, 758, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys758_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys758[31]? = some ⟨6, 758, 1, 7, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨6, 763, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys763[162]? = some ⟨6, 763, 4, 6, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨6, 763, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys763[176]? = some ⟨6, 763, 4, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨6, 766, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys766[93]? = some ⟨6, 766, 4, 5, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨6, 955, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys955[81]? = some ⟨6, 955, 3, 9, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨6, 1780, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1780[19]? = some ⟨6, 1780, 2, 6, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨6, 1780, 2, 6, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1780[20]? = some ⟨6, 1780, 2, 6, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨6, 1780, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1780[21]? = some ⟨6, 1780, 2, 6, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨6, 1780, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1780[26]? = some ⟨6, 1780, 2, 7, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨6, 1780, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1780[27]? = some ⟨6, 1780, 2, 7, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨6, 1780, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1780[28]? = some ⟨6, 1780, 2, 7, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨6, 1780, 2, 7, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1780[29]? = some ⟨6, 1780, 2, 7, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨6, 1780, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1780[30]? = some ⟨6, 1780, 2, 7, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨6, 1780, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1780[31]? = some ⟨6, 1780, 2, 7, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨6, 1780, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1780[36]? = some ⟨6, 1780, 4, 4, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨6, 1780, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1780[37]? = some ⟨6, 1780, 4, 4, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨6, 1781, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1781[113]? = some ⟨6, 1781, 4, 5, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨6, 1781, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1781[134]? = some ⟨6, 1781, 4, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨6, 1783, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1783[114]? = some ⟨6, 1783, 4, 7, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨6, 1789, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1789[101]? = some ⟨6, 1789, 4, 5, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨6, 1789, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1789[114]? = some ⟨6, 1789, 4, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨6, 1885, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1885[172]? = some ⟨6, 1885, 4, 9, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨6, 1885, 8, 9, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1885[221]? = some ⟨6, 1885, 8, 9, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨6, 2013, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2013_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2013[91]? = some ⟨6, 2013, 4, 9, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨6, 5875, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨6, 5875, 4, 6, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨6, 5879, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨6, 5879, 4, 7, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨6, 5911, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨6, 5911, 0, 10, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨6, 5943, 4, 10, #[0, 0, 0, 0, 0, 1]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[0]? = some ⟨6, 5943, 4, 10, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨6, 5943, 4, 12, #[0, 0, 0, 0, 0, 1]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[1]? = some ⟨6, 5943, 4, 12, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨6, 5948, 2, 5, #[0, 1, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[0]? = some ⟨6, 5948, 2, 5, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨6, 5949, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[0]? = some ⟨6, 5949, 4, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨6, 6007, 4, 10, #[0, 0, 0, 0, 0, 1]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[0]? = some ⟨6, 6007, 4, 10, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨6, 6010, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[0]? = some ⟨6, 6010, 4, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨6, 6010, 4, 12, #[0, 0, 0, 0, 0, 1]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[1]? = some ⟨6, 6010, 4, 12, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨6, 6011, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[0]? = some ⟨6, 6011, 4, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨6, 6011, 4, 12, #[0, 0, 0, 0, 0, 1]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[1]? = some ⟨6, 6011, 4, 12, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨6, 6014, 8, 10, #[0, 0, 0, 0, 0, 1]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[0]? = some ⟨6, 6014, 8, 10, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨6, 6015, 8, 10, #[0, 0, 0, 0, 0, 1]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[0]? = some ⟨6, 6015, 8, 10, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨7, 6644, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[0]? = some ⟨7, 6644, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨7, 6644, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[1]? = some ⟨7, 6644, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨7, 6830, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[0]? = some ⟨7, 6830, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨7, 6830, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[1]? = some ⟨7, 6830, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨7, 6830, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[2]? = some ⟨7, 6830, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨7, 7156, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[0]? = some ⟨7, 7156, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨7, 7156, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[1]? = some ⟨7, 7156, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨7, 7156, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[2]? = some ⟨7, 7156, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨7, 7861, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[0]? = some ⟨7, 7861, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨7, 7861, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[1]? = some ⟨7, 7861, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨7, 15340, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[0]? = some ⟨7, 15340, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨7, 15340, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[1]? = some ⟨7, 15340, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨7, 39463, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[0]? = some ⟨7, 39463, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 39463, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[1]? = some ⟨7, 39463, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 39532, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[0]? = some ⟨7, 39532, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 39532, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[1]? = some ⟨7, 39532, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 39664, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[0]? = some ⟨7, 39664, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 39664, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[1]? = some ⟨7, 39664, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 39665, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[0]? = some ⟨7, 39665, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 39665, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[1]? = some ⟨7, 39665, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 39665, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[2]? = some ⟨7, 39665, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 39672, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[0]? = some ⟨7, 39672, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 39672, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[1]? = some ⟨7, 39672, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 39672, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[2]? = some ⟨7, 39672, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 40502, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[0]? = some ⟨7, 40502, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 40502, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[1]? = some ⟨7, 40502, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 42221, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[0]? = some ⟨7, 42221, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 42221, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[1]? = some ⟨7, 42221, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 42221, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[2]? = some ⟨7, 42221, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 42221, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[3]? = some ⟨7, 42221, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 42221, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[4]? = some ⟨7, 42221, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 42414, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[0]? = some ⟨7, 42414, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 42414, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[1]? = some ⟨7, 42414, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 44008, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[0]? = some ⟨7, 44008, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 44008, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[1]? = some ⟨7, 44008, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 44008, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[2]? = some ⟨7, 44008, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 44008, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[3]? = some ⟨7, 44008, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 44008, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[4]? = some ⟨7, 44008, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 44012, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[0]? = some ⟨7, 44012, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 44012, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[1]? = some ⟨7, 44012, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 44012, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[2]? = some ⟨7, 44012, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 44012, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[3]? = some ⟨7, 44012, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 44012, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[4]? = some ⟨7, 44012, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 44024, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[0]? = some ⟨7, 44024, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 44024, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[1]? = some ⟨7, 44024, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 44024, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[2]? = some ⟨7, 44024, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 44024, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[3]? = some ⟨7, 44024, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 44024, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[4]? = some ⟨7, 44024, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 44342, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[0]? = some ⟨7, 44342, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 44342, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[1]? = some ⟨7, 44342, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 44342, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[2]? = some ⟨7, 44342, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 44342, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[3]? = some ⟨7, 44342, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 44342, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[4]? = some ⟨7, 44342, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 44461, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[0]? = some ⟨7, 44461, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 44461, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[1]? = some ⟨7, 44461, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 44461, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[2]? = some ⟨7, 44461, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 44857, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[0]? = some ⟨7, 44857, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 44857, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[1]? = some ⟨7, 44857, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 44857, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[2]? = some ⟨7, 44857, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 48049, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[0]? = some ⟨7, 48049, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 48049, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[1]? = some ⟨7, 48049, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 48049, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[2]? = some ⟨7, 48049, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 48108, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[0]? = some ⟨7, 48108, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 48108, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[1]? = some ⟨7, 48108, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨7, 48108, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[2]? = some ⟨7, 48108, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target111 : VerifiedReplayKey :=
  ⟨⟨7, 48112, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[0]? = some ⟨7, 48112, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target112 : VerifiedReplayKey :=
  ⟨⟨7, 48112, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[1]? = some ⟨7, 48112, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target113 : VerifiedReplayKey :=
  ⟨⟨7, 48112, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[2]? = some ⟨7, 48112, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target114 : VerifiedReplayKey :=
  ⟨⟨7, 48116, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[0]? = some ⟨7, 48116, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target115 : VerifiedReplayKey :=
  ⟨⟨7, 48116, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[1]? = some ⟨7, 48116, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target116 : VerifiedReplayKey :=
  ⟨⟨7, 48116, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[2]? = some ⟨7, 48116, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target117 : VerifiedReplayKey :=
  ⟨⟨7, 48560, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[0]? = some ⟨7, 48560, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target118 : VerifiedReplayKey :=
  ⟨⟨7, 48560, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[1]? = some ⟨7, 48560, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target119 : VerifiedReplayKey :=
  ⟨⟨7, 48689, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[0]? = some ⟨7, 48689, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target120 : VerifiedReplayKey :=
  ⟨⟨7, 48689, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[1]? = some ⟨7, 48689, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target121 : VerifiedReplayKey :=
  ⟨⟨7, 48689, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[2]? = some ⟨7, 48689, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target122 : VerifiedReplayKey :=
  ⟨⟨7, 48693, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _
    (List.mem_of_getElem? (show keys49[0]? = some ⟨7, 48693, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target123 : VerifiedReplayKey :=
  ⟨⟨7, 48693, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _
    (List.mem_of_getElem? (show keys49[1]? = some ⟨7, 48693, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target124 : VerifiedReplayKey :=
  ⟨⟨7, 48693, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _
    (List.mem_of_getElem? (show keys49[2]? = some ⟨7, 48693, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target125 : VerifiedReplayKey :=
  ⟨⟨7, 48693, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _
    (List.mem_of_getElem? (show keys49[3]? = some ⟨7, 48693, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target126 : VerifiedReplayKey :=
  ⟨⟨7, 48693, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _
    (List.mem_of_getElem? (show keys49[4]? = some ⟨7, 48693, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target127 : VerifiedReplayKey :=
  ⟨⟨7, 48694, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[0]? = some ⟨7, 48694, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target128 : VerifiedReplayKey :=
  ⟨⟨7, 48694, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[1]? = some ⟨7, 48694, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target129 : VerifiedReplayKey :=
  ⟨⟨7, 48694, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[2]? = some ⟨7, 48694, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target130 : VerifiedReplayKey :=
  ⟨⟨7, 48694, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[3]? = some ⟨7, 48694, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target131 : VerifiedReplayKey :=
  ⟨⟨7, 48694, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[4]? = some ⟨7, 48694, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target132 : VerifiedReplayKey :=
  ⟨⟨7, 48700, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _
    (List.mem_of_getElem? (show keys51[0]? = some ⟨7, 48700, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target133 : VerifiedReplayKey :=
  ⟨⟨7, 48700, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _
    (List.mem_of_getElem? (show keys51[1]? = some ⟨7, 48700, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target134 : VerifiedReplayKey :=
  ⟨⟨7, 48821, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart52.property _
    (List.mem_of_getElem? (show keys52[0]? = some ⟨7, 48821, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target135 : VerifiedReplayKey :=
  ⟨⟨7, 48821, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart52.property _
    (List.mem_of_getElem? (show keys52[1]? = some ⟨7, 48821, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target136 : VerifiedReplayKey :=
  ⟨⟨7, 48821, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart52.property _
    (List.mem_of_getElem? (show keys52[2]? = some ⟨7, 48821, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target137 : VerifiedReplayKey :=
  ⟨⟨7, 58997, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart53.property _
    (List.mem_of_getElem? (show keys53[0]? = some ⟨7, 58997, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target138 : VerifiedReplayKey :=
  ⟨⟨7, 58997, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart53.property _
    (List.mem_of_getElem? (show keys53[1]? = some ⟨7, 58997, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target139 : VerifiedReplayKey :=
  ⟨⟨7, 58997, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart53.property _
    (List.mem_of_getElem? (show keys53[2]? = some ⟨7, 58997, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target140 : VerifiedReplayKey :=
  ⟨⟨7, 58997, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart53.property _
    (List.mem_of_getElem? (show keys53[3]? = some ⟨7, 58997, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target141 : VerifiedReplayKey :=
  ⟨⟨7, 58997, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart53.property _
    (List.mem_of_getElem? (show keys53[4]? = some ⟨7, 58997, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target142 : VerifiedReplayKey :=
  ⟨⟨7, 111594, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart54.property _
    (List.mem_of_getElem? (show keys54[0]? = some ⟨7, 111594, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target143 : VerifiedReplayKey :=
  ⟨⟨7, 111594, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart54.property _
    (List.mem_of_getElem? (show keys54[1]? = some ⟨7, 111594, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target144 : VerifiedReplayKey :=
  ⟨⟨7, 111594, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart54.property _
    (List.mem_of_getElem? (show keys54[2]? = some ⟨7, 111594, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target145 : VerifiedReplayKey :=
  ⟨⟨7, 111594, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart54.property _
    (List.mem_of_getElem? (show keys54[3]? = some ⟨7, 111594, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target146 : VerifiedReplayKey :=
  ⟨⟨7, 111594, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart54.property _
    (List.mem_of_getElem? (show keys54[4]? = some ⟨7, 111594, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target147 : VerifiedReplayKey :=
  ⟨⟨7, 111979, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart55.property _
    (List.mem_of_getElem? (show keys55[0]? = some ⟨7, 111979, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target148 : VerifiedReplayKey :=
  ⟨⟨7, 111979, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart55.property _
    (List.mem_of_getElem? (show keys55[1]? = some ⟨7, 111979, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target149 : VerifiedReplayKey :=
  ⟨⟨7, 111979, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart55.property _
    (List.mem_of_getElem? (show keys55[2]? = some ⟨7, 111979, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target150 : VerifiedReplayKey :=
  ⟨⟨7, 113640, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart56.property _
    (List.mem_of_getElem? (show keys56[0]? = some ⟨7, 113640, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target151 : VerifiedReplayKey :=
  ⟨⟨7, 113640, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart56.property _
    (List.mem_of_getElem? (show keys56[1]? = some ⟨7, 113640, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target152 : VerifiedReplayKey :=
  ⟨⟨7, 113640, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart56.property _
    (List.mem_of_getElem? (show keys56[2]? = some ⟨7, 113640, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target153 : VerifiedReplayKey :=
  ⟨⟨7, 113641, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart57.property _
    (List.mem_of_getElem? (show keys57[0]? = some ⟨7, 113641, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target154 : VerifiedReplayKey :=
  ⟨⟨7, 113641, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart57.property _
    (List.mem_of_getElem? (show keys57[1]? = some ⟨7, 113641, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target155 : VerifiedReplayKey :=
  ⟨⟨7, 113641, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart57.property _
    (List.mem_of_getElem? (show keys57[2]? = some ⟨7, 113641, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target156 : VerifiedReplayKey :=
  ⟨⟨7, 113961, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart58.property _
    (List.mem_of_getElem? (show keys58[0]? = some ⟨7, 113961, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target157 : VerifiedReplayKey :=
  ⟨⟨7, 113961, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart58.property _
    (List.mem_of_getElem? (show keys58[1]? = some ⟨7, 113961, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target158 : VerifiedReplayKey :=
  ⟨⟨7, 113961, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart58.property _
    (List.mem_of_getElem? (show keys58[2]? = some ⟨7, 113961, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target159 : VerifiedReplayKey :=
  ⟨⟨7, 113963, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart59.property _
    (List.mem_of_getElem? (show keys59[0]? = some ⟨7, 113963, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target160 : VerifiedReplayKey :=
  ⟨⟨7, 113963, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart59.property _
    (List.mem_of_getElem? (show keys59[1]? = some ⟨7, 113963, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target161 : VerifiedReplayKey :=
  ⟨⟨7, 113963, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart59.property _
    (List.mem_of_getElem? (show keys59[2]? = some ⟨7, 113963, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target162 : VerifiedReplayKey :=
  ⟨⟨7, 113963, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart59.property _
    (List.mem_of_getElem? (show keys59[3]? = some ⟨7, 113963, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target163 : VerifiedReplayKey :=
  ⟨⟨7, 113963, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart59.property _
    (List.mem_of_getElem? (show keys59[4]? = some ⟨7, 113963, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target164 : VerifiedReplayKey :=
  ⟨⟨7, 113967, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart60.property _
    (List.mem_of_getElem? (show keys60[0]? = some ⟨7, 113967, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target165 : VerifiedReplayKey :=
  ⟨⟨7, 113967, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart60.property _
    (List.mem_of_getElem? (show keys60[1]? = some ⟨7, 113967, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target166 : VerifiedReplayKey :=
  ⟨⟨7, 113967, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart60.property _
    (List.mem_of_getElem? (show keys60[2]? = some ⟨7, 113967, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target167 : VerifiedReplayKey :=
  ⟨⟨7, 113969, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart61.property _
    (List.mem_of_getElem? (show keys61[0]? = some ⟨7, 113969, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target168 : VerifiedReplayKey :=
  ⟨⟨7, 113969, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart61.property _
    (List.mem_of_getElem? (show keys61[1]? = some ⟨7, 113969, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target169 : VerifiedReplayKey :=
  ⟨⟨7, 113969, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart61.property _
    (List.mem_of_getElem? (show keys61[2]? = some ⟨7, 113969, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target170 : VerifiedReplayKey :=
  ⟨⟨7, 113970, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart62.property _
    (List.mem_of_getElem? (show keys62[0]? = some ⟨7, 113970, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target171 : VerifiedReplayKey :=
  ⟨⟨7, 113970, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart62.property _
    (List.mem_of_getElem? (show keys62[1]? = some ⟨7, 113970, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target172 : VerifiedReplayKey :=
  ⟨⟨7, 113970, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart62.property _
    (List.mem_of_getElem? (show keys62[2]? = some ⟨7, 113970, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target173 : VerifiedReplayKey :=
  ⟨⟨7, 113970, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart62.property _
    (List.mem_of_getElem? (show keys62[3]? = some ⟨7, 113970, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target174 : VerifiedReplayKey :=
  ⟨⟨7, 113970, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart62.property _
    (List.mem_of_getElem? (show keys62[4]? = some ⟨7, 113970, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target175 : VerifiedReplayKey :=
  ⟨⟨7, 113971, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart63.property _
    (List.mem_of_getElem? (show keys63[0]? = some ⟨7, 113971, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target176 : VerifiedReplayKey :=
  ⟨⟨7, 113971, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart63.property _
    (List.mem_of_getElem? (show keys63[1]? = some ⟨7, 113971, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target177 : VerifiedReplayKey :=
  ⟨⟨7, 113971, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart63.property _
    (List.mem_of_getElem? (show keys63[2]? = some ⟨7, 113971, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target178 : VerifiedReplayKey :=
  ⟨⟨7, 113971, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart63.property _
    (List.mem_of_getElem? (show keys63[3]? = some ⟨7, 113971, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target179 : VerifiedReplayKey :=
  ⟨⟨7, 113971, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart63.property _
    (List.mem_of_getElem? (show keys63[4]? = some ⟨7, 113971, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target180 : VerifiedReplayKey :=
  ⟨⟨7, 113974, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart64.property _
    (List.mem_of_getElem? (show keys64[0]? = some ⟨7, 113974, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target181 : VerifiedReplayKey :=
  ⟨⟨7, 113974, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart64.property _
    (List.mem_of_getElem? (show keys64[1]? = some ⟨7, 113974, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target182 : VerifiedReplayKey :=
  ⟨⟨7, 113974, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart64.property _
    (List.mem_of_getElem? (show keys64[2]? = some ⟨7, 113974, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target183 : VerifiedReplayKey :=
  ⟨⟨7, 113975, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart65.property _
    (List.mem_of_getElem? (show keys65[0]? = some ⟨7, 113975, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target184 : VerifiedReplayKey :=
  ⟨⟨7, 113975, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart65.property _
    (List.mem_of_getElem? (show keys65[1]? = some ⟨7, 113975, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target185 : VerifiedReplayKey :=
  ⟨⟨7, 113975, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart65.property _
    (List.mem_of_getElem? (show keys65[2]? = some ⟨7, 113975, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target186 : VerifiedReplayKey :=
  ⟨⟨7, 113977, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart66.property _
    (List.mem_of_getElem? (show keys66[0]? = some ⟨7, 113977, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target187 : VerifiedReplayKey :=
  ⟨⟨7, 113977, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart66.property _
    (List.mem_of_getElem? (show keys66[1]? = some ⟨7, 113977, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target188 : VerifiedReplayKey :=
  ⟨⟨7, 113977, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart66.property _
    (List.mem_of_getElem? (show keys66[2]? = some ⟨7, 113977, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target189 : VerifiedReplayKey :=
  ⟨⟨7, 113978, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart67.property _
    (List.mem_of_getElem? (show keys67[0]? = some ⟨7, 113978, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target190 : VerifiedReplayKey :=
  ⟨⟨7, 113978, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart67.property _
    (List.mem_of_getElem? (show keys67[1]? = some ⟨7, 113978, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target191 : VerifiedReplayKey :=
  ⟨⟨7, 113978, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart67.property _
    (List.mem_of_getElem? (show keys67[2]? = some ⟨7, 113978, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target192 : VerifiedReplayKey :=
  ⟨⟨7, 113978, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart67.property _
    (List.mem_of_getElem? (show keys67[3]? = some ⟨7, 113978, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target193 : VerifiedReplayKey :=
  ⟨⟨7, 113978, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart67.property _
    (List.mem_of_getElem? (show keys67[4]? = some ⟨7, 113978, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target194 : VerifiedReplayKey :=
  ⟨⟨7, 113979, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart68.property _
    (List.mem_of_getElem? (show keys68[0]? = some ⟨7, 113979, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target195 : VerifiedReplayKey :=
  ⟨⟨7, 113979, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart68.property _
    (List.mem_of_getElem? (show keys68[1]? = some ⟨7, 113979, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target196 : VerifiedReplayKey :=
  ⟨⟨7, 113979, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart68.property _
    (List.mem_of_getElem? (show keys68[2]? = some ⟨7, 113979, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target197 : VerifiedReplayKey :=
  ⟨⟨7, 113979, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart68.property _
    (List.mem_of_getElem? (show keys68[3]? = some ⟨7, 113979, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target198 : VerifiedReplayKey :=
  ⟨⟨7, 113979, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart68.property _
    (List.mem_of_getElem? (show keys68[4]? = some ⟨7, 113979, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target199 : VerifiedReplayKey :=
  ⟨⟨7, 113982, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart69.property _
    (List.mem_of_getElem? (show keys69[0]? = some ⟨7, 113982, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target200 : VerifiedReplayKey :=
  ⟨⟨7, 113982, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart69.property _
    (List.mem_of_getElem? (show keys69[1]? = some ⟨7, 113982, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target201 : VerifiedReplayKey :=
  ⟨⟨7, 113982, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart69.property _
    (List.mem_of_getElem? (show keys69[2]? = some ⟨7, 113982, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target202 : VerifiedReplayKey :=
  ⟨⟨7, 113983, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart70.property _
    (List.mem_of_getElem? (show keys70[0]? = some ⟨7, 113983, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target203 : VerifiedReplayKey :=
  ⟨⟨7, 113983, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart70.property _
    (List.mem_of_getElem? (show keys70[1]? = some ⟨7, 113983, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target204 : VerifiedReplayKey :=
  ⟨⟨7, 113983, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart70.property _
    (List.mem_of_getElem? (show keys70[2]? = some ⟨7, 113983, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 4 ⟨1780, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-438021) 67108864, #[(⟨6, 1780, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1780, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39463, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113640, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113961, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target15, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove17), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove67), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove22), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove53), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove23), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove68), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove24), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove54), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove25), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove69), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove30), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove57), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove31), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove70), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove32), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove58), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove33), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove71), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove97), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove61), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove98), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove72), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove40), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove62), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove41), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove73), (target186, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove46), (target189, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove65), (target194, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove47), (target190, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove74), (target196, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove48), (target199, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove66), (target202, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove49)]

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
  replayPatternAt 4 ⟨1780, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (665867) 33554432, #[(⟨6, 1780, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1780, 2, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39532, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48112, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113640, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113969, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(target14, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove17), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove75), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove26), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove55), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove27), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove76), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove28), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove56), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove29), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove69), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove30), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove57), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove31), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove70), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove32), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove58), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove33), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove77), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove42), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove63), (target175, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove43), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove78), (target177, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove44), (target180, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove64), (target183, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove45), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove73), (target186, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove46), (target189, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove65), (target194, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove47), (target190, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove74), (target196, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove48), (target199, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove66), (target202, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove49)]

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
  replayPatternAt 4 ⟨1780, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-134371) 67108864, #[(⟨6, 1780, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1780, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39664, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48689, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113961, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113969, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(target13, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove17), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove79), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove34), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove59), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove35), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove80), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove36), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove104), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove37), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove71), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove97), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove61), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove98), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove72), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove40), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove62), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove41), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove77), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove42), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove63), (target175, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove43), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove78), (target177, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove44), (target180, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove64), (target183, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove45), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove73), (target186, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove46), (target189, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove65), (target194, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove47), (target190, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove74), (target196, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove48), (target199, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove66), (target202, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove49)]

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
  replayPatternAt 3 ⟨187, (0, 4), (1, 3), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-3633379) 33554432, #[(⟨5, 187, 3, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 187, 3, 5, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 1780, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 8, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 4, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 4, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6007, 4, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5948, 2, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 4, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 8, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 4, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 8, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove0), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove82), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove83), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove84), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove100), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove86), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove101), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove88), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove102), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove106), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove10), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove11), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove12), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove13), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove14), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove15), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove16)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 4), (1, 3), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-693803) 8388608, #[(⟨5, 187, 3, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 187, 3, 5, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 695, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 4, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6007, 4, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5875, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 8, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5879, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 8, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove0), (target6, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove91), (target9, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove92), (target12, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove93), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove94), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove3), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove4), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove7), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove8), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove84), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove100), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove88), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove102), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove11), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove12), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove15), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove16)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 4), (1, 3), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-3931945) 33554432, #[(⟨5, 187, 3, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 187, 3, 5, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 695, 7, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 8, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 4, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6007, 4, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 4, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5875, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 8, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 4, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5879, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 8, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove0), (target7, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove103), (target10, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove96), (target12, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove93), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove94), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove5), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove6), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove7), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove8), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove86), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove101), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove88), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove102), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove13), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove14), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove15), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove16)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 4), (1, 3), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-2303449) 33554432, #[(⟨5, 187, 3, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 187, 3, 5, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 635, 3, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5911, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 4, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 4, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6007, 4, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 4, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5879, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 8, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove0), (target5, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove95), (target9, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove92), (target10, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove96), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove94), (target11, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove2), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove4), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove6), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove8), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove83), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove100), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove101), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove102), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove10), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove12), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove14), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove16)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 4), (1, 3), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (-1797011) 67108864, #[(⟨5, 187, 3, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 187, 3, 5, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 758, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5948, 2, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 4, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5875, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 8, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 4, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5879, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 8, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove0), (target8, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove107), (target11, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove2), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove3), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove4), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove5), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove6), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove7), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove8), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove106), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove10), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove11), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove12), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove13), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove14), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove15), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove16)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 4 ⟨1780, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (-2223601) 67108864, #[(⟨6, 1780, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1780, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6644, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48689, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113961, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113969, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(target21, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove17), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove18), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove19), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove20), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove21), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove22), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove23), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove24), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove25), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove26), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove27), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove28), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove29), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove30), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove31), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove32), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove33), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove34), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove35), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove36), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove37), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove38), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove98), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove40), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove41), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove42), (target176, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove43), (target178, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove44), (target184, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove45), (target187, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove46), (target195, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove47), (target197, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove48), (target203, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove49)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex0 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  replayPatternAt 4 ⟨1780, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (-351193) 67108864, #[(⟨6, 1780, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1780, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7861, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48112, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113640, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target20, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove17), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove51), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove19), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove52), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove21), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove53), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove23), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove54), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove25), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove55), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove27), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove56), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove29), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove57), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove31), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove58), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove33), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove59), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove35), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove60), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove37), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove61), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove98), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove62), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove41), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove63), (target176, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove43), (target181, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove64), (target184, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove45), (target191, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove65), (target195, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove47), (target200, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove66), (target203, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove49)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex1 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 4 ⟨1780, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-226957) 16777216, #[(⟨6, 1780, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1780, 2, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6830, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7861, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48112, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113640, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target19, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove17), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove105), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove20), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove52), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove21), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove68), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove24), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove54), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove25), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove76), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove28), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove56), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove29), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove70), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove32), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove58), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove33), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove80), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove36), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove60), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove37), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove72), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove40), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove62), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove41), (target173, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove78), (target178, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove44), (target181, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove64), (target184, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove45), (target192, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove74), (target197, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove48), (target200, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove66), (target203, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove49)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex2 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 4 ⟨1780, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-16291) 67108864, #[(⟨6, 1780, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1780, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39463, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113640, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113961, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target18, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove17), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove67), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove22), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove53), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove23), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove68), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove24), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove54), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove25), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove69), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove30), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove57), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove31), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove70), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove32), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove58), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove33), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove71), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove38), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove61), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove98), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove72), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove40), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove62), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove41), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove73), (target187, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove46), (target191, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove65), (target195, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove47), (target192, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove74), (target197, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove48), (target200, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove66), (target203, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove49)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex3 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 4 ⟨1780, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (-3305595) 67108864, #[(⟨6, 1780, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1780, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39532, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48112, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113640, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113969, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(target17, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove17), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove75), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove26), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove55), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove27), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove76), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove28), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove56), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove29), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove69), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove30), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove57), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove31), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove70), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove32), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove58), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove33), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove81), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove42), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove63), (target176, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove43), (target173, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove78), (target178, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove44), (target181, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove64), (target184, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove45), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove73), (target187, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove46), (target191, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove65), (target195, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove47), (target192, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove74), (target197, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove48), (target200, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove66), (target203, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove49)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex4 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  replayPatternAt 4 ⟨1780, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (3684885) 67108864, #[(⟨6, 1780, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1780, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39664, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48689, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113961, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113969, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target16, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove17), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove79), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove34), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove59), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove35), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove80), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove36), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove60), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove37), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove71), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove38), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove61), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove98), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove72), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove40), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove62), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove41), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove81), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove42), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove63), (target176, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove43), (target173, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove78), (target178, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove44), (target181, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove64), (target184, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove45), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove73), (target187, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove46), (target191, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove65), (target195, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove47), (target192, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove74), (target197, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove48), (target200, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove66), (target203, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove49)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex5 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 4 ⟨1780, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (142555) 4194304, #[(⟨6, 1780, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1780, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6644, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15340, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48108, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48116, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113641, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48689, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48821, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113961, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113967, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113969, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113975, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113983, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(target23, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove17), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove18), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove19), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove20), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove21), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove22), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove23), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove24), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove25), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove26), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove108), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove109), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove29), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove30), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove31), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove32), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove33), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove34), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove35), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove36), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove37), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove38), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove39), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove40), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove41), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove42), (target179, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove43), (target179, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove44), (target185, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove45), (target188, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove46), (target198, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove47), (target198, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove48), (target204, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove49)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex0 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 4 ⟨1780, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-3123383) 67108864, #[(⟨6, 1780, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1780, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6830, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7861, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48112, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113640, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target22, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove50), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove51), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove19), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove52), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove21), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove53), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove23), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove54), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove25), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove55), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove108), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove56), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove29), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove57), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove31), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove58), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove33), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove59), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove35), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove60), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove37), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove61), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove39), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove62), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove41), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove110), (target179, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove43), (target182, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove64), (target185, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove45), (target193, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove111), (target198, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove47), (target201, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove66), (target204, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove49)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10208
