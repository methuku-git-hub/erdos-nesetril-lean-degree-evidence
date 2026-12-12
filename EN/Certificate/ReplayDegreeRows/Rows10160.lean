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
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part005
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayCompact.Counts6Part014
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayCompact.Counts6Part018
public import EN.Certificate.ReplayCompact.Counts6Part019
public import EN.Certificate.ReplayDegreeMaskMoves.Rows09984
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759
public import EN.Certificate.ReplayPreparedTargets

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows10160

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys15 : List PatternKey := [⟨6, 2046, 2, 7, #[0, 0, 1, 0, 0, 0]⟩]

theorem keysOK15 : sharedTargetsWithActionsOK (2046 : ActiveMask 4) ReplayCompact.Counts6.actions112 keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, sharedTargetsWithActionsOK_sound (2046 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions112 ReplayCompact.Counts6.actionsOK112 _ keysOK15⟩

def keys16 : List PatternKey := [⟨6, 4063, 6, 10, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK16 : sharedTargetsWithActionsOK (4063 : ActiveMask 4) ReplayCompact.Counts6.actions116 keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, sharedTargetsWithActionsOK_sound (4063 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions116 ReplayCompact.Counts6.actionsOK116 _ keysOK16⟩

def keys17 : List PatternKey := [⟨6, 5875, 4, 4, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK17 : sharedTargetsWithActionsOK (5875 : ActiveMask 4) ReplayCompact.Counts6.actions121 keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, sharedTargetsWithActionsOK_sound (5875 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions121 ReplayCompact.Counts6.actionsOK121 _ keysOK17⟩

def keys18 : List PatternKey := [⟨6, 5879, 4, 4, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK18 : sharedTargetsWithActionsOK (5879 : ActiveMask 4) ReplayCompact.Counts6.actions122 keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, sharedTargetsWithActionsOK_sound (5879 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions122 ReplayCompact.Counts6.actionsOK122 _ keysOK18⟩

def keys19 : List PatternKey := [⟨6, 5911, 0, 0, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK19 : sharedTargetsWithActionsOK (5911 : ActiveMask 4) ReplayCompact.Counts6.actions126 keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, sharedTargetsWithActionsOK_sound (5911 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions126 ReplayCompact.Counts6.actionsOK126 _ keysOK19⟩

def keys20 : List PatternKey := [⟨6, 5943, 4, 4, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK20 : sharedTargetsWithActionsOK (5943 : ActiveMask 4) ReplayCompact.Counts6.actions129 keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, sharedTargetsWithActionsOK_sound (5943 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions129 ReplayCompact.Counts6.actionsOK129 _ keysOK20⟩

def keys21 : List PatternKey := [⟨6, 5948, 4, 4, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK21 : sharedTargetsWithActionsOK (5948 : ActiveMask 4) ReplayCompact.Counts6.actions130 keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, sharedTargetsWithActionsOK_sound (5948 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions130 ReplayCompact.Counts6.actionsOK130 _ keysOK21⟩

def keys22 : List PatternKey := [⟨6, 5949, 4, 4, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK22 : sharedTargetsWithActionsOK (5949 : ActiveMask 4) ReplayCompact.Counts6.actions131 keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, sharedTargetsWithActionsOK_sound (5949 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions131 ReplayCompact.Counts6.actionsOK131 _ keysOK22⟩

def keys23 : List PatternKey := [⟨6, 6007, 4, 4, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK23 : sharedTargetsWithActionsOK (6007 : ActiveMask 4) ReplayCompact.Counts6.actions134 keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, sharedTargetsWithActionsOK_sound (6007 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions134 ReplayCompact.Counts6.actionsOK134 _ keysOK23⟩

def keys24 : List PatternKey := [⟨6, 6010, 4, 4, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK24 : sharedTargetsWithActionsOK (6010 : ActiveMask 4) ReplayCompact.Counts6.actions135 keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, sharedTargetsWithActionsOK_sound (6010 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions135 ReplayCompact.Counts6.actionsOK135 _ keysOK24⟩

def keys25 : List PatternKey := [⟨6, 6011, 0, 12, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6011, 3, 6, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6011, 4, 4, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK25 : sharedTargetsWithActionsOK (6011 : ActiveMask 4) ReplayCompact.Counts6.actions136 keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, sharedTargetsWithActionsOK_sound (6011 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions136 ReplayCompact.Counts6.actionsOK136 _ keysOK25⟩

def keys26 : List PatternKey := [⟨6, 6014, 8, 8, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK26 : sharedTargetsWithActionsOK (6014 : ActiveMask 4) ReplayCompact.Counts6.actions137 keys26 = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, sharedTargetsWithActionsOK_sound (6014 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions137 ReplayCompact.Counts6.actionsOK137 _ keysOK26⟩

def keys27 : List PatternKey := [⟨6, 6015, 8, 8, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK27 : sharedTargetsWithActionsOK (6015 : ActiveMask 4) ReplayCompact.Counts6.actions138 keys27 = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, sharedTargetsWithActionsOK_sound (6015 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions138 ReplayCompact.Counts6.actionsOK138 _ keysOK27⟩

def keys28 : List PatternKey := [⟨6, 7103, 5, 12, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7103, 7, 9, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK28 : sharedTargetsWithActionsOK (7103 : ActiveMask 4) ReplayCompact.Counts6.actions146 keys28 = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, sharedTargetsWithActionsOK_sound (7103 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions146 ReplayCompact.Counts6.actionsOK146 _ keysOK28⟩

def keys29 : List PatternKey := [⟨6, 7166, 1, 7, #[0, 0, 0, 1, 0, 0]⟩]

theorem keysOK29 : sharedTargetsWithActionsOK (7166 : ActiveMask 4) ReplayCompact.Counts6.actions147 keys29 = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, sharedTargetsWithActionsOK_sound (7166 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions147 ReplayCompact.Counts6.actionsOK147 _ keysOK29⟩

def keys30 : List PatternKey := [⟨6, 8159, 6, 11, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK30 : sharedTargetsWithActionsOK (8159 : ActiveMask 4) ReplayCompact.Counts6.actions150 keys30 = true := by
  decide +kernel

def targetPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys30, sharedTargetsWithActionsOK_sound (8159 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions150 ReplayCompact.Counts6.actionsOK150 _ keysOK30⟩

def keys31 : List PatternKey := [⟨6, 15870, 1, 6, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK31 : sharedTargetsWithActionsOK (15870 : ActiveMask 4) ReplayCompact.Counts6.actions152 keys31 = true := by
  decide +kernel

def targetPart31 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys31, sharedTargetsWithActionsOK_sound (15870 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions152 ReplayCompact.Counts6.actionsOK152 _ keysOK31⟩

def keys32 : List PatternKey := [⟨6, 15871, 10, 13, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK32 : sharedTargetsWithActionsOK (15871 : ActiveMask 4) ReplayCompact.Counts6.actions153 keys32 = true := by
  decide +kernel

def targetPart32 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys32, sharedTargetsWithActionsOK_sound (15871 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions153 ReplayCompact.Counts6.actionsOK153 _ keysOK32⟩

def keys33 : List PatternKey := [⟨7, 6591, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK33 : sharedTargetsOK_seven (6591 : ActiveMask 5) keys33 = true := by
  decide +kernel

def targetPart33 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys33, sharedTargetsOK_seven_sound (6591 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK33⟩

def keys34 : List PatternKey := [⟨7, 7087, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK34 : sharedTargetsOK_seven (7087 : ActiveMask 5) keys34 = true := by
  decide +kernel

def targetPart34 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys34, sharedTargetsOK_seven_sound (7087 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK34⟩

def keys35 : List PatternKey := [⟨7, 7103, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK35 : sharedTargetsOK_seven (7103 : ActiveMask 5) keys35 = true := by
  decide +kernel

def targetPart35 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys35, sharedTargetsOK_seven_sound (7103 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK35⟩

def keys36 : List PatternKey := [⟨7, 15279, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK36 : sharedTargetsOK_seven (15279 : ActiveMask 5) keys36 = true := by
  decide +kernel

def targetPart36 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys36, sharedTargetsOK_seven_sound (15279 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK36⟩

def keys37 : List PatternKey := [⟨7, 15295, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK37 : sharedTargetsOK_seven (15295 : ActiveMask 5) keys37 = true := by
  decide +kernel

def targetPart37 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys37, sharedTargetsOK_seven_sound (15295 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK37⟩

def keys38 : List PatternKey := [⟨7, 43887, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43887, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK38 : sharedTargetsOK_seven (43887 : ActiveMask 5) keys38 = true := by
  decide +kernel

def targetPart38 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys38, sharedTargetsOK_seven_sound (43887 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK38⟩

def keys39 : List PatternKey := [⟨7, 43903, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43903, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK39 : sharedTargetsOK_seven (43903 : ActiveMask 5) keys39 = true := by
  decide +kernel

def targetPart39 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys39, sharedTargetsOK_seven_sound (43903 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK39⟩

def keys40 : List PatternKey := [⟨7, 48055, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK40 : sharedTargetsOK_seven (48055 : ActiveMask 5) keys40 = true := by
  decide +kernel

def targetPart40 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys40, sharedTargetsOK_seven_sound (48055 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK40⟩

def keys41 : List PatternKey := [⟨7, 48063, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK41 : sharedTargetsOK_seven (48063 : ActiveMask 5) keys41 = true := by
  decide +kernel

def targetPart41 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys41, sharedTargetsOK_seven_sound (48063 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK41⟩

def keys42 : List PatternKey := [⟨7, 58935, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 58935, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK42 : sharedTargetsOK_seven (58935 : ActiveMask 5) keys42 = true := by
  decide +kernel

def targetPart42 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys42, sharedTargetsOK_seven_sound (58935 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK42⟩

def keys43 : List PatternKey := [⟨7, 58943, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 58943, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK43 : sharedTargetsOK_seven (58943 : ActiveMask 5) keys43 = true := by
  decide +kernel

def targetPart43 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys43, sharedTargetsOK_seven_sound (58943 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK43⟩

def keys44 : List PatternKey := [⟨7, 59067, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59067, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59067, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59067, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK44 : sharedTargetsOK_seven (59067 : ActiveMask 5) keys44 = true := by
  decide +kernel

def targetPart44 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys44, sharedTargetsOK_seven_sound (59067 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK44⟩

def keys45 : List PatternKey := [⟨7, 59071, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59071, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59071, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59071, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK45 : sharedTargetsOK_seven (59071 : ActiveMask 5) keys45 = true := by
  decide +kernel

def targetPart45 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys45, sharedTargetsOK_seven_sound (59071 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK45⟩

def keys46 : List PatternKey := [⟨7, 61115, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61115, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61115, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK46 : sharedTargetsOK_seven (61115 : ActiveMask 5) keys46 = true := by
  decide +kernel

def targetPart46 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys46, sharedTargetsOK_seven_sound (61115 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK46⟩

def keys47 : List PatternKey := [⟨7, 61119, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61119, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61119, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK47 : sharedTargetsOK_seven (61119 : ActiveMask 5) keys47 = true := by
  decide +kernel

def targetPart47 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys47, sharedTargetsOK_seven_sound (61119 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK47⟩

def keys48 : List PatternKey := [⟨7, 111614, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK48 : sharedTargetsOK_seven (111614 : ActiveMask 5) keys48 = true := by
  decide +kernel

def targetPart48 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys48, sharedTargetsOK_seven_sound (111614 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK48⟩

def keys49 : List PatternKey := [⟨7, 111615, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK49 : sharedTargetsOK_seven (111615 : ActiveMask 5) keys49 = true := by
  decide +kernel

def targetPart49 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys49, sharedTargetsOK_seven_sound (111615 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK49⟩

def keys50 : List PatternKey := [⟨7, 111998, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111998, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111998, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111998, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK50 : sharedTargetsOK_seven (111998 : ActiveMask 5) keys50 = true := by
  decide +kernel

def targetPart50 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys50, sharedTargetsOK_seven_sound (111998 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK50⟩

def keys51 : List PatternKey := [⟨7, 111999, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111999, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111999, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111999, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK51 : sharedTargetsOK_seven (111999 : ActiveMask 5) keys51 = true := by
  decide +kernel

def targetPart51 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys51, sharedTargetsOK_seven_sound (111999 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK51⟩

def keys52 : List PatternKey := [⟨7, 112126, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112126, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112126, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112126, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK52 : sharedTargetsOK_seven (112126 : ActiveMask 5) keys52 = true := by
  decide +kernel

def targetPart52 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys52, sharedTargetsOK_seven_sound (112126 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK52⟩

def keys53 : List PatternKey := [⟨7, 112127, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112127, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112127, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112127, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK53 : sharedTargetsOK_seven (112127 : ActiveMask 5) keys53 = true := by
  decide +kernel

def targetPart53 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys53, sharedTargetsOK_seven_sound (112127 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK53⟩

def keys54 : List PatternKey := [⟨7, 112638, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112638, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK54 : sharedTargetsOK_seven (112638 : ActiveMask 5) keys54 = true := by
  decide +kernel

def targetPart54 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys54, sharedTargetsOK_seven_sound (112638 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK54⟩

def keys55 : List PatternKey := [⟨7, 112639, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112639, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK55 : sharedTargetsOK_seven (112639 : ActiveMask 5) keys55 = true := by
  decide +kernel

def targetPart55 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys55, sharedTargetsOK_seven_sound (112639 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK55⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨5, 187, 3, 3, #[0, 0, 0, 0, 2]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys187[123]? = some ⟨5, 187, 3, 3, #[0, 0, 0, 0, 2]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨5, 187, 3, 3, #[0, 0, 1, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys187[128]? = some ⟨5, 187, 3, 3, #[0, 0, 1, 0, 1]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨5, 187, 3, 3, #[1, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys187[133]? = some ⟨5, 187, 3, 3, #[1, 0, 0, 0, 1]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨5, 495, 5, 8, #[1, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys495[119]? = some ⟨5, 495, 5, 8, #[1, 0, 0, 0, 1]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨5, 495, 5, 8, #[2, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys495[120]? = some ⟨5, 495, 5, 8, #[2, 0, 0, 0, 0]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨6, 635, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys635_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys635[38]? = some ⟨6, 635, 3, 3, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨6, 695, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys695_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys695[177]? = some ⟨6, 695, 7, 7, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨6, 763, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys763_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys763[148]? = some ⟨6, 763, 4, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨6, 766, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys766[87]? = some ⟨6, 766, 4, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨6, 955, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys955[87]? = some ⟨6, 955, 9, 9, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨6, 1759, 6, 7, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1759_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1759[51]? = some ⟨6, 1759, 6, 7, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨6, 1759, 6, 10, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1759_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1759[57]? = some ⟨6, 1759, 6, 10, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨6, 1759, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1759_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1759[58]? = some ⟨6, 1759, 6, 10, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨6, 1759, 6, 10, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1759_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1759[59]? = some ⟨6, 1759, 6, 10, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨6, 1780, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1780[5]? = some ⟨6, 1780, 2, 2, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨6, 1781, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1781[106]? = some ⟨6, 1781, 4, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨6, 1783, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1783[95]? = some ⟨6, 1783, 4, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨6, 1789, 2, 10, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1789[92]? = some ⟨6, 1789, 2, 10, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨6, 1789, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1789[95]? = some ⟨6, 1789, 4, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨6, 1885, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1885[235]? = some ⟨6, 1885, 9, 9, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨6, 2013, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2013_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2013[98]? = some ⟨6, 2013, 9, 9, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨6, 2015, 6, 10, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2015[198]? = some ⟨6, 2015, 6, 10, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨6, 2046, 2, 7, #[0, 0, 1, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨6, 2046, 2, 7, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨6, 4063, 6, 10, #[1, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[0]? = some ⟨6, 4063, 6, 10, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨6, 5875, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[0]? = some ⟨6, 5875, 4, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨6, 5879, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[0]? = some ⟨6, 5879, 4, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨6, 5911, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[0]? = some ⟨6, 5911, 0, 0, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨6, 5943, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[0]? = some ⟨6, 5943, 4, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨6, 5948, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[0]? = some ⟨6, 5948, 4, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨6, 5949, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[0]? = some ⟨6, 5949, 4, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨6, 6007, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[0]? = some ⟨6, 6007, 4, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨6, 6010, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[0]? = some ⟨6, 6010, 4, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨6, 6011, 0, 12, #[0, 0, 1, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[0]? = some ⟨6, 6011, 0, 12, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨6, 6011, 3, 6, #[0, 0, 1, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[1]? = some ⟨6, 6011, 3, 6, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨6, 6011, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[2]? = some ⟨6, 6011, 4, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨6, 6014, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[0]? = some ⟨6, 6014, 8, 8, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨6, 6015, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[0]? = some ⟨6, 6015, 8, 8, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨6, 7103, 5, 12, #[1, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[0]? = some ⟨6, 7103, 5, 12, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨6, 7103, 7, 9, #[1, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[1]? = some ⟨6, 7103, 7, 9, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨6, 7166, 1, 7, #[0, 0, 0, 1, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[0]? = some ⟨6, 7166, 1, 7, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨6, 8159, 6, 11, #[1, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[0]? = some ⟨6, 8159, 6, 11, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨6, 15870, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[0]? = some ⟨6, 15870, 1, 6, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨6, 15871, 10, 13, #[0, 1, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[0]? = some ⟨6, 15871, 10, 13, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨7, 6591, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[0]? = some ⟨7, 6591, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨7, 7087, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[0]? = some ⟨7, 7087, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨7, 7103, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[0]? = some ⟨7, 7103, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨7, 15279, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[0]? = some ⟨7, 15279, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨7, 15295, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[0]? = some ⟨7, 15295, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨7, 43887, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[0]? = some ⟨7, 43887, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨7, 43887, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[1]? = some ⟨7, 43887, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨7, 43903, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[0]? = some ⟨7, 43903, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨7, 43903, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[1]? = some ⟨7, 43903, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨7, 48055, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[0]? = some ⟨7, 48055, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨7, 48063, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[0]? = some ⟨7, 48063, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨7, 58935, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[0]? = some ⟨7, 58935, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨7, 58935, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[1]? = some ⟨7, 58935, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨7, 58943, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[0]? = some ⟨7, 58943, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨7, 58943, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[1]? = some ⟨7, 58943, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨7, 59067, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[0]? = some ⟨7, 59067, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 59067, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[1]? = some ⟨7, 59067, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 59067, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[2]? = some ⟨7, 59067, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 59067, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[3]? = some ⟨7, 59067, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 59071, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[0]? = some ⟨7, 59071, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 59071, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[1]? = some ⟨7, 59071, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 59071, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[2]? = some ⟨7, 59071, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 59071, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[3]? = some ⟨7, 59071, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 61115, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[0]? = some ⟨7, 61115, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 61115, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[1]? = some ⟨7, 61115, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 61115, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[2]? = some ⟨7, 61115, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 61119, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[0]? = some ⟨7, 61119, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 61119, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[1]? = some ⟨7, 61119, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 61119, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[2]? = some ⟨7, 61119, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 111614, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[0]? = some ⟨7, 111614, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 111615, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _
    (List.mem_of_getElem? (show keys49[0]? = some ⟨7, 111615, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 111998, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[0]? = some ⟨7, 111998, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 111998, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[1]? = some ⟨7, 111998, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 111998, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[2]? = some ⟨7, 111998, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 111998, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[3]? = some ⟨7, 111998, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 111999, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _
    (List.mem_of_getElem? (show keys51[0]? = some ⟨7, 111999, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 111999, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _
    (List.mem_of_getElem? (show keys51[1]? = some ⟨7, 111999, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 111999, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _
    (List.mem_of_getElem? (show keys51[2]? = some ⟨7, 111999, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 111999, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _
    (List.mem_of_getElem? (show keys51[3]? = some ⟨7, 111999, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 112126, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart52.property _
    (List.mem_of_getElem? (show keys52[0]? = some ⟨7, 112126, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 112126, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart52.property _
    (List.mem_of_getElem? (show keys52[1]? = some ⟨7, 112126, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 112126, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart52.property _
    (List.mem_of_getElem? (show keys52[2]? = some ⟨7, 112126, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 112126, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart52.property _
    (List.mem_of_getElem? (show keys52[3]? = some ⟨7, 112126, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 112127, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart53.property _
    (List.mem_of_getElem? (show keys53[0]? = some ⟨7, 112127, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 112127, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart53.property _
    (List.mem_of_getElem? (show keys53[1]? = some ⟨7, 112127, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 112127, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart53.property _
    (List.mem_of_getElem? (show keys53[2]? = some ⟨7, 112127, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 112127, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart53.property _
    (List.mem_of_getElem? (show keys53[3]? = some ⟨7, 112127, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 112638, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart54.property _
    (List.mem_of_getElem? (show keys54[0]? = some ⟨7, 112638, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 112638, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart54.property _
    (List.mem_of_getElem? (show keys54[1]? = some ⟨7, 112638, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 112639, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart55.property _
    (List.mem_of_getElem? (show keys55[0]? = some ⟨7, 112639, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 112639, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart55.property _
    (List.mem_of_getElem? (show keys55[1]? = some ⟨7, 112639, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 4 ⟨1759, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-326163) 16777216, #[(⟨6, 1759, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1759, 6, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 58935, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58943, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59071, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111998, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111999, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111998, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111999, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112126, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112127, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61115, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112638, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112639, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target10, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove126), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove218), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove173), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove197), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove174), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove209), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove175), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove198), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove176), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove216), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove177), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove199), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove178), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove231), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove228), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove200), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove180), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove219), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove181), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove201), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove182), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove250), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove248), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove202), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove184), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove217), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove185), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove203), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove186), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove212), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove187), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove204), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove188)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex5 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 3 ⟨495, (1, 3), (2, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (13501) 33554432, #[(⟨5, 495, 5, 8, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 495, 5, 8, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 6, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 10, #[1, 0, 0, 0, 0, 0]⟩, -4), (⟨6, 4063, 6, 10, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 5, 12, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 7, 9, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 6, 11, #[1, 0, 0, 0, 0, 0]⟩, -4), (⟨6, 15871, 10, 13, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove125), (target13, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove126), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove127), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove251), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove129), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove130), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove131), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove132), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove133), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove252), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove135), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove136), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove253), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove138), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove139), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove254), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove242)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex0 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 3 ⟨495, (1, 3), (2, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-383553) 33554432, #[(⟨5, 495, 5, 8, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 495, 5, 8, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 2, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 5, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 7, #[0, 0, 0, 1, 0, 0]⟩, -3), (⟨6, 8159, 6, 11, #[1, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 6011, 3, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15870, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 10, 13, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove255), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove142), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove127), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove143), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove129), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove144), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove131), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove232), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove133), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove146), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove135), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove256), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove253), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove148), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove139), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove244), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove242)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 3 ⟨495, (1, 3), (2, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-383553) 33554432, #[(⟨5, 495, 5, 8, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 495, 5, 8, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 2, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 7, #[0, 0, 0, 1, 0, 0]⟩, -3), (⟨6, 8159, 6, 11, #[1, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 6011, 0, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 5, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15870, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 10, 13, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove255), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove142), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove127), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove143), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove129), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove144), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove131), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove232), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove133), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove146), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove135), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove256), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove253), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove148), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove139), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove244), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove242)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 3 ⟨495, (1, 3), (2, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-383553) 33554432, #[(⟨5, 495, 5, 8, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 495, 5, 8, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 2, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 5, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 7, #[0, 0, 0, 1, 0, 0]⟩, -3), (⟨6, 8159, 6, 11, #[1, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 2046, 2, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15870, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 10, 13, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove255), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove142), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove127), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove143), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove129), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove144), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove131), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove232), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove133), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove146), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove135), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove256), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove253), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove148), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove139), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove244), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove242)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 3 ⟨495, (1, 3), (2, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-383553) 33554432, #[(⟨5, 495, 5, 8, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 495, 5, 8, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 2, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 5, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 7, #[0, 0, 0, 1, 0, 0]⟩, -3), (⟨6, 8159, 6, 11, #[1, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 2046, 2, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15870, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 10, 13, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove255), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove142), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove127), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove143), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove129), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove144), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove131), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove232), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove133), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove146), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove135), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove256), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove253), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove148), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove139), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove244), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove242)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 4 ⟨1759, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-525759) 67108864, #[(⟨6, 1759, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1759, 6, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6591, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 15295, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43903, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43903, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48063, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 111615, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58943, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 61119, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111999, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111999, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112127, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 112639, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(target13, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove126), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove157), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove158), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove257), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove160), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove161), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove162), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove163), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove164), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove258), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove166), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove167), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove259), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove169), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove170), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove260), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove172), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove173), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove174), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove261), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove176), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove177), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove178), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove179), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove180), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove262), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove182), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove183), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove263), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove185), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove186), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove264), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove188)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex0 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  replayPatternAt 4 ⟨1759, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (183103) 67108864, #[(⟨6, 1759, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1759, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 7087, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 48063, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 43887, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 112127, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 111998, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112638, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112639, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(target12, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove241), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove189), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove158), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove190), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove160), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove191), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove162), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove192), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove164), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove193), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove166), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove265), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove259), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove195), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove170), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove196), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove172), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove197), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove174), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove198), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove176), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove199), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove178), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove200), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove180), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove201), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove182), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove266), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove263), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove203), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove186), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove204), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove188)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex1 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 4 ⟨1759, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (183103) 67108864, #[(⟨6, 1759, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1759, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 7087, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 48063, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 43887, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 112127, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 111998, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112638, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112639, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(target12, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove241), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove189), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove158), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove190), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove160), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove191), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove162), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove192), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove164), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove193), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove166), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove265), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove259), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove195), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove170), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove196), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove172), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove197), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove174), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove198), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove176), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove199), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove178), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove200), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove180), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove201), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove182), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove266), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove263), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove203), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove186), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove204), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove188)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex1 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  replayPatternAt 4 ⟨1759, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (183103) 67108864, #[(⟨6, 1759, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1759, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 7087, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 48063, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 15279, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 112127, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 61115, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112638, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112639, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target12, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove241), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove189), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove158), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove190), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove160), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove191), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove162), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove192), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove164), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove193), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove166), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove265), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove259), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove195), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove170), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove196), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove172), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove197), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove174), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove198), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove176), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove199), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove178), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove200), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove180), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove201), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove182), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove266), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove263), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove203), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove186), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove204), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove188)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex1 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 4 ⟨1759, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (183103) 67108864, #[(⟨6, 1759, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1759, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 7087, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 48063, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 15279, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 112127, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 61115, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112638, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112639, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target12, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove241), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove189), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove158), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove190), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove160), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove191), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove162), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove192), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove164), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove193), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove166), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove265), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove259), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove195), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove170), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove196), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove172), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove197), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove174), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove198), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove176), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove199), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove178), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove200), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove180), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove201), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove182), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove266), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove263), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove203), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove186), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove204), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove188)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex1 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 4 ⟨1759, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-590311) 33554432, #[(⟨6, 1759, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1759, 6, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 58935, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58943, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 59071, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 61115, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61119, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111998, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111999, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111998, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111999, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112126, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 112127, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 112638, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112639, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target11, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove126), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove218), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove173), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove197), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove174), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove267), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove261), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove198), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove176), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove216), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove177), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove199), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove178), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove210), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove179), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove200), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove180), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove268), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove262), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove201), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove182), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove211), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove183), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove266), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove263), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove217), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove185), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove203), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove186), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove269), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove264), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove204), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove188)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex5 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (1251613) 33554432, #[(⟨5, 187, 3, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 187, 3, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 1780, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 2013, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6007, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5948, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6014, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6015, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove270), (target14, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove271), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove272), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove273), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove274), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove275), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove276), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove277), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove278), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove279), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove280), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove281), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove282), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove283), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove284), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove285), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove286)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-137899) 67108864, #[(⟨5, 187, 3, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 187, 3, 3, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 695, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6007, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5875, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5879, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove287), (target6, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove288), (target7, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove289), (target9, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove290), (target16, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove291), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove292), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove293), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove294), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove295), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove273), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove274), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove277), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove278), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove281), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove282), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove285), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove286)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def row14 : WeightedRow := ⟨mkRat (-137899) 67108864, #[(⟨5, 187, 3, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 187, 3, 3, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 695, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6007, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5875, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5879, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

def pattern15 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-58669) 8388608, #[(⟨5, 187, 3, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 187, 3, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 635, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5911, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 5943, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 1783, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6007, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6011, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 5879, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove270), (target5, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove296), (target7, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove289), (target7, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove297), (target16, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove291), (target8, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove298), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove293), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove299), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove295), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove272), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove274), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove276), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove278), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove280), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove282), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove284), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove286)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10160
