module
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063
public import ENReplay.DegreeTransfer.Extensions
public import ENReplay.DegreeTransfer.P001
public import ENReplay.DegreeTransfer.P002
public import ENReplay.DegreeTransfer.P005
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeDirect
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size5Part004
public import EN.Certificate.ReplayCatalogueKeys.Size6Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part004
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import ENReplay.Keys.P002
public import ENReplay.Keys.P004
public import ENReplay.Keys.P005
public import ENReplay.Keys.P006
public import ENReplay.Keys.P007
public import ENReplay.Keys.P009
public import ENReplay.Keys.P011
public import ENReplay.Keys.P012
public import ENReplay.Keys.P013
public import ENReplay.Keys.P014
public import ENReplay.Keys.P015
public import ENReplay.Keys.P016
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import ENReplay.Keys.P020
public import ENReplay.Keys.P021
public import ENReplay.Keys.P022
public import ENReplay.Keys.P029
public import ENReplay.Keys.P030
public import ENReplay.Keys.P031
public import ENReplay.Keys.P032
public import ENReplay.Keys.P033
public import ENReplay.Keys.P034
public import ENReplay.Keys.P035
public import ENReplay.Keys.P036
public import ENReplay.Keys.P010
public import ENReplay.Keys.P017

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows02752

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04191 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (1731013) 67108864, #[(⟨6, 127, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 127, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2423, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6591, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04195, EN.Certificate.DegreeTransfer.P002.m0782), (EN.Certificate.SharedKeys.v16324, EN.Certificate.DegreeTransfer.P005.m1820), (EN.Certificate.SharedKeys.v16392, EN.Certificate.DegreeTransfer.P005.m1773), (EN.Certificate.SharedKeys.v16602, EN.Certificate.DegreeTransfer.P005.m1804), (EN.Certificate.SharedKeys.v16663, EN.Certificate.DegreeTransfer.P005.m1774), (EN.Certificate.SharedKeys.v17712, EN.Certificate.DegreeTransfer.P005.m1821), (EN.Certificate.SharedKeys.v17728, EN.Certificate.DegreeTransfer.P005.m1833), (EN.Certificate.SharedKeys.v17884, EN.Certificate.DegreeTransfer.P005.m1806), (EN.Certificate.SharedKeys.v17911, EN.Certificate.DegreeTransfer.P005.m1778), (EN.Certificate.SharedKeys.v18318, EN.Certificate.DegreeTransfer.P005.m1822), (EN.Certificate.SharedKeys.v18361, EN.Certificate.DegreeTransfer.P005.m1781), (EN.Certificate.SharedKeys.v18759, EN.Certificate.DegreeTransfer.P005.m1808), (EN.Certificate.SharedKeys.v18812, EN.Certificate.DegreeTransfer.P005.m1782), (EN.Certificate.SharedKeys.v19279, EN.Certificate.DegreeTransfer.P005.m1823), (EN.Certificate.SharedKeys.v19321, EN.Certificate.DegreeTransfer.P005.m1785), (EN.Certificate.SharedKeys.v19825, EN.Certificate.DegreeTransfer.P005.m1810), (EN.Certificate.SharedKeys.v19876, EN.Certificate.DegreeTransfer.P005.m1786), (EN.Certificate.SharedKeys.v18329, EN.Certificate.DegreeTransfer.P005.m1824), (EN.Certificate.SharedKeys.v18366, EN.Certificate.DegreeTransfer.P005.m1789), (EN.Certificate.SharedKeys.v18772, EN.Certificate.DegreeTransfer.P005.m1812), (EN.Certificate.SharedKeys.v18818, EN.Certificate.DegreeTransfer.P005.m1790), (EN.Certificate.SharedKeys.v19283, EN.Certificate.DegreeTransfer.P005.m1825), (EN.Certificate.SharedKeys.v19325, EN.Certificate.DegreeTransfer.P005.m1793), (EN.Certificate.SharedKeys.v19830, EN.Certificate.DegreeTransfer.P005.m1814), (EN.Certificate.SharedKeys.v19881, EN.Certificate.DegreeTransfer.P005.m1794), (EN.Certificate.SharedKeys.v20301, EN.Certificate.DegreeTransfer.P005.m1826), (EN.Certificate.SharedKeys.v20349, EN.Certificate.DegreeTransfer.P005.m1797), (EN.Certificate.SharedKeys.v20580, EN.Certificate.DegreeTransfer.P005.m1816), (EN.Certificate.SharedKeys.v20638, EN.Certificate.DegreeTransfer.P005.m1798), (EN.Certificate.SharedKeys.v20709, EN.Certificate.DegreeTransfer.P005.m1827), (EN.Certificate.SharedKeys.v20746, EN.Certificate.DegreeTransfer.P005.m1801), (EN.Certificate.SharedKeys.v20776, EN.Certificate.DegreeTransfer.P005.m1818), (EN.Certificate.SharedKeys.v20803, EN.Certificate.DegreeTransfer.P005.m1802)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.DegreeTransfer.Extensions.x4_127_2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04191 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (618255) 33554432, #[(⟨6, 127, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 127, 3, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2423, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6591, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04194, EN.Certificate.DegreeTransfer.P002.m0782), (EN.Certificate.SharedKeys.v16326, EN.Certificate.DegreeTransfer.P005.m1834), (EN.Certificate.SharedKeys.v16393, EN.Certificate.DegreeTransfer.P005.m1775), (EN.Certificate.SharedKeys.v16604, EN.Certificate.DegreeTransfer.P005.m1805), (EN.Certificate.SharedKeys.v16664, EN.Certificate.DegreeTransfer.P005.m1776), (EN.Certificate.SharedKeys.v17712, EN.Certificate.DegreeTransfer.P005.m1821), (EN.Certificate.SharedKeys.v17728, EN.Certificate.DegreeTransfer.P005.m1833), (EN.Certificate.SharedKeys.v17884, EN.Certificate.DegreeTransfer.P005.m1806), (EN.Certificate.SharedKeys.v17911, EN.Certificate.DegreeTransfer.P005.m1778), (EN.Certificate.SharedKeys.v18319, EN.Certificate.DegreeTransfer.P005.m1830), (EN.Certificate.SharedKeys.v18362, EN.Certificate.DegreeTransfer.P005.m1783), (EN.Certificate.SharedKeys.v18760, EN.Certificate.DegreeTransfer.P005.m1809), (EN.Certificate.SharedKeys.v18813, EN.Certificate.DegreeTransfer.P005.m1784), (EN.Certificate.SharedKeys.v19279, EN.Certificate.DegreeTransfer.P005.m1823), (EN.Certificate.SharedKeys.v19321, EN.Certificate.DegreeTransfer.P005.m1785), (EN.Certificate.SharedKeys.v19825, EN.Certificate.DegreeTransfer.P005.m1810), (EN.Certificate.SharedKeys.v19876, EN.Certificate.DegreeTransfer.P005.m1786), (EN.Certificate.SharedKeys.v18330, EN.Certificate.DegreeTransfer.P005.m1835), (EN.Certificate.SharedKeys.v18367, EN.Certificate.DegreeTransfer.P005.m1791), (EN.Certificate.SharedKeys.v18773, EN.Certificate.DegreeTransfer.P005.m1813), (EN.Certificate.SharedKeys.v18819, EN.Certificate.DegreeTransfer.P005.m1792), (EN.Certificate.SharedKeys.v19283, EN.Certificate.DegreeTransfer.P005.m1825), (EN.Certificate.SharedKeys.v19325, EN.Certificate.DegreeTransfer.P005.m1793), (EN.Certificate.SharedKeys.v19830, EN.Certificate.DegreeTransfer.P005.m1814), (EN.Certificate.SharedKeys.v19881, EN.Certificate.DegreeTransfer.P005.m1794), (EN.Certificate.SharedKeys.v20302, EN.Certificate.DegreeTransfer.P005.m1832), (EN.Certificate.SharedKeys.v20350, EN.Certificate.DegreeTransfer.P005.m1799), (EN.Certificate.SharedKeys.v20581, EN.Certificate.DegreeTransfer.P005.m1817), (EN.Certificate.SharedKeys.v20639, EN.Certificate.DegreeTransfer.P005.m1800), (EN.Certificate.SharedKeys.v20709, EN.Certificate.DegreeTransfer.P005.m1827), (EN.Certificate.SharedKeys.v20746, EN.Certificate.DegreeTransfer.P005.m1801), (EN.Certificate.SharedKeys.v20776, EN.Certificate.DegreeTransfer.P005.m1818), (EN.Certificate.SharedKeys.v20803, EN.Certificate.DegreeTransfer.P005.m1802)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.DegreeTransfer.Extensions.x4_127_3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04191 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (722943) 33554432, #[(⟨6, 127, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 127, 3, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2875, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7743, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7807, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04193, EN.Certificate.DegreeTransfer.P002.m0782), (EN.Certificate.SharedKeys.v16800, EN.Certificate.DegreeTransfer.P005.m1829), (EN.Certificate.SharedKeys.v16844, EN.Certificate.DegreeTransfer.P005.m1779), (EN.Certificate.SharedKeys.v17146, EN.Certificate.DegreeTransfer.P005.m1807), (EN.Certificate.SharedKeys.v17216, EN.Certificate.DegreeTransfer.P005.m1780), (EN.Certificate.SharedKeys.v18318, EN.Certificate.DegreeTransfer.P005.m1822), (EN.Certificate.SharedKeys.v18361, EN.Certificate.DegreeTransfer.P005.m1781), (EN.Certificate.SharedKeys.v18759, EN.Certificate.DegreeTransfer.P005.m1808), (EN.Certificate.SharedKeys.v18812, EN.Certificate.DegreeTransfer.P005.m1782), (EN.Certificate.SharedKeys.v18319, EN.Certificate.DegreeTransfer.P005.m1830), (EN.Certificate.SharedKeys.v18362, EN.Certificate.DegreeTransfer.P005.m1783), (EN.Certificate.SharedKeys.v18760, EN.Certificate.DegreeTransfer.P005.m1809), (EN.Certificate.SharedKeys.v18813, EN.Certificate.DegreeTransfer.P005.m1784), (EN.Certificate.SharedKeys.v19279, EN.Certificate.DegreeTransfer.P005.m1823), (EN.Certificate.SharedKeys.v19321, EN.Certificate.DegreeTransfer.P005.m1785), (EN.Certificate.SharedKeys.v19825, EN.Certificate.DegreeTransfer.P005.m1810), (EN.Certificate.SharedKeys.v19876, EN.Certificate.DegreeTransfer.P005.m1786), (EN.Certificate.SharedKeys.v19912, EN.Certificate.DegreeTransfer.P005.m1831), (EN.Certificate.SharedKeys.v19934, EN.Certificate.DegreeTransfer.P005.m1795), (EN.Certificate.SharedKeys.v19962, EN.Certificate.DegreeTransfer.P005.m1815), (EN.Certificate.SharedKeys.v19990, EN.Certificate.DegreeTransfer.P005.m1796), (EN.Certificate.SharedKeys.v20301, EN.Certificate.DegreeTransfer.P005.m1826), (EN.Certificate.SharedKeys.v20349, EN.Certificate.DegreeTransfer.P005.m1797), (EN.Certificate.SharedKeys.v20580, EN.Certificate.DegreeTransfer.P005.m1816), (EN.Certificate.SharedKeys.v20638, EN.Certificate.DegreeTransfer.P005.m1798), (EN.Certificate.SharedKeys.v20302, EN.Certificate.DegreeTransfer.P005.m1832), (EN.Certificate.SharedKeys.v20350, EN.Certificate.DegreeTransfer.P005.m1799), (EN.Certificate.SharedKeys.v20581, EN.Certificate.DegreeTransfer.P005.m1817), (EN.Certificate.SharedKeys.v20639, EN.Certificate.DegreeTransfer.P005.m1800), (EN.Certificate.SharedKeys.v20709, EN.Certificate.DegreeTransfer.P005.m1827), (EN.Certificate.SharedKeys.v20746, EN.Certificate.DegreeTransfer.P005.m1801), (EN.Certificate.SharedKeys.v20776, EN.Certificate.DegreeTransfer.P005.m1818), (EN.Certificate.SharedKeys.v20803, EN.Certificate.DegreeTransfer.P005.m1802)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.DegreeTransfer.Extensions.x4_127_4 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04191 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1607) 8388608, #[(⟨6, 127, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 127, 3, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2875, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7743, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7807, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04192, EN.Certificate.DegreeTransfer.P002.m0782), (EN.Certificate.SharedKeys.v16809, EN.Certificate.DegreeTransfer.P005.m1836), (EN.Certificate.SharedKeys.v16853, EN.Certificate.DegreeTransfer.P005.m1787), (EN.Certificate.SharedKeys.v17157, EN.Certificate.DegreeTransfer.P005.m1811), (EN.Certificate.SharedKeys.v17227, EN.Certificate.DegreeTransfer.P005.m1788), (EN.Certificate.SharedKeys.v18329, EN.Certificate.DegreeTransfer.P005.m1824), (EN.Certificate.SharedKeys.v18366, EN.Certificate.DegreeTransfer.P005.m1789), (EN.Certificate.SharedKeys.v18772, EN.Certificate.DegreeTransfer.P005.m1812), (EN.Certificate.SharedKeys.v18818, EN.Certificate.DegreeTransfer.P005.m1790), (EN.Certificate.SharedKeys.v18330, EN.Certificate.DegreeTransfer.P005.m1835), (EN.Certificate.SharedKeys.v18367, EN.Certificate.DegreeTransfer.P005.m1791), (EN.Certificate.SharedKeys.v18773, EN.Certificate.DegreeTransfer.P005.m1813), (EN.Certificate.SharedKeys.v18819, EN.Certificate.DegreeTransfer.P005.m1792), (EN.Certificate.SharedKeys.v19283, EN.Certificate.DegreeTransfer.P005.m1825), (EN.Certificate.SharedKeys.v19325, EN.Certificate.DegreeTransfer.P005.m1793), (EN.Certificate.SharedKeys.v19830, EN.Certificate.DegreeTransfer.P005.m1814), (EN.Certificate.SharedKeys.v19881, EN.Certificate.DegreeTransfer.P005.m1794), (EN.Certificate.SharedKeys.v19912, EN.Certificate.DegreeTransfer.P005.m1831), (EN.Certificate.SharedKeys.v19934, EN.Certificate.DegreeTransfer.P005.m1795), (EN.Certificate.SharedKeys.v19962, EN.Certificate.DegreeTransfer.P005.m1815), (EN.Certificate.SharedKeys.v19990, EN.Certificate.DegreeTransfer.P005.m1796), (EN.Certificate.SharedKeys.v20301, EN.Certificate.DegreeTransfer.P005.m1826), (EN.Certificate.SharedKeys.v20349, EN.Certificate.DegreeTransfer.P005.m1797), (EN.Certificate.SharedKeys.v20580, EN.Certificate.DegreeTransfer.P005.m1816), (EN.Certificate.SharedKeys.v20638, EN.Certificate.DegreeTransfer.P005.m1798), (EN.Certificate.SharedKeys.v20302, EN.Certificate.DegreeTransfer.P005.m1832), (EN.Certificate.SharedKeys.v20350, EN.Certificate.DegreeTransfer.P005.m1799), (EN.Certificate.SharedKeys.v20581, EN.Certificate.DegreeTransfer.P005.m1817), (EN.Certificate.SharedKeys.v20639, EN.Certificate.DegreeTransfer.P005.m1800), (EN.Certificate.SharedKeys.v20709, EN.Certificate.DegreeTransfer.P005.m1827), (EN.Certificate.SharedKeys.v20746, EN.Certificate.DegreeTransfer.P005.m1801), (EN.Certificate.SharedKeys.v20776, EN.Certificate.DegreeTransfer.P005.m1818), (EN.Certificate.SharedKeys.v20803, EN.Certificate.DegreeTransfer.P005.m1802)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.DegreeTransfer.Extensions.x4_127_5 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00591 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-955703) 33554432, #[(⟨4, 31, 1, 1, #[0, 2, 0, 0]⟩, 1), (⟨4, 31, 1, 1, #[0, 3, 0, 0]⟩, -1), (⟨5, 63, 4, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 1, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 223, 4, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 223, 6, 6, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 3, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 495, 5, 5, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 511, 2, 2, #[0, 0, 2, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00594, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v01677, EN.Certificate.DegreeTransfer.P002.m0768), (EN.Certificate.SharedKeys.v01785, EN.Certificate.DegreeTransfer.P002.m0769), (EN.Certificate.SharedKeys.v03033, EN.Certificate.DegreeTransfer.P002.m0770), (EN.Certificate.SharedKeys.v03349, EN.Certificate.DegreeTransfer.P002.m0771), (EN.Certificate.SharedKeys.v03075, EN.Certificate.DegreeTransfer.P002.m0772), (EN.Certificate.SharedKeys.v03474, EN.Certificate.DegreeTransfer.P002.m0773), (EN.Certificate.SharedKeys.v03615, EN.Certificate.DegreeTransfer.P002.m0822), (EN.Certificate.SharedKeys.v03711, EN.Certificate.DegreeTransfer.P002.m0834)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00591 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-325723) 16777216, #[(⟨4, 31, 1, 1, #[0, 2, 0, 0]⟩, 1), (⟨4, 31, 1, 1, #[1, 2, 0, 0]⟩, -1), (⟨5, 63, 1, 1, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 1, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 2, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 255, 3, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 0, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 511, 2, 2, #[0, 0, 2, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00604, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v01534, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v01785, EN.Certificate.DegreeTransfer.P002.m0769), (EN.Certificate.SharedKeys.v02794, EN.Certificate.DegreeTransfer.P002.m0817), (EN.Certificate.SharedKeys.v03349, EN.Certificate.DegreeTransfer.P002.m0771), (EN.Certificate.SharedKeys.v02933, EN.Certificate.DegreeTransfer.P002.m0820), (EN.Certificate.SharedKeys.v03474, EN.Certificate.DegreeTransfer.P002.m0773), (EN.Certificate.SharedKeys.v03522, EN.Certificate.DegreeTransfer.P002.m0835), (EN.Certificate.SharedKeys.v03711, EN.Certificate.DegreeTransfer.P002.m0834)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00591 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1498929) 67108864, #[(⟨4, 31, 1, 1, #[0, 2, 0, 0]⟩, 1), (⟨4, 31, 1, 1, #[0, 2, 1, 0]⟩, -1), (⟨5, 187, 0, 0, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 223, 4, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 1, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 495, 5, 5, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 0, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 511, 2, 2, #[0, 0, 2, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00593, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v02037, EN.Certificate.DegreeTransfer.P002.m0780), (EN.Certificate.SharedKeys.v02794, EN.Certificate.DegreeTransfer.P002.m0817), (EN.Certificate.SharedKeys.v03033, EN.Certificate.DegreeTransfer.P002.m0770), (EN.Certificate.SharedKeys.v03349, EN.Certificate.DegreeTransfer.P002.m0771), (EN.Certificate.SharedKeys.v03094, EN.Certificate.DegreeTransfer.P002.m0781), (EN.Certificate.SharedKeys.v03522, EN.Certificate.DegreeTransfer.P002.m0835), (EN.Certificate.SharedKeys.v03615, EN.Certificate.DegreeTransfer.P002.m0822), (EN.Certificate.SharedKeys.v03711, EN.Certificate.DegreeTransfer.P002.m0834)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00591 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-910081) 8388608, #[(⟨4, 31, 1, 1, #[0, 2, 0, 0]⟩, 1), (⟨4, 31, 1, 1, #[0, 2, 0, 1]⟩, -1), (⟨5, 187, 5, 5, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 223, 6, 6, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 2, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 255, 3, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 1, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 495, 5, 5, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 0, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 511, 2, 2, #[0, 0, 2, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00592, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v02248, EN.Certificate.DegreeTransfer.P002.m0814), (EN.Certificate.SharedKeys.v02933, EN.Certificate.DegreeTransfer.P002.m0820), (EN.Certificate.SharedKeys.v03075, EN.Certificate.DegreeTransfer.P002.m0772), (EN.Certificate.SharedKeys.v03474, EN.Certificate.DegreeTransfer.P002.m0773), (EN.Certificate.SharedKeys.v03094, EN.Certificate.DegreeTransfer.P002.m0781), (EN.Certificate.SharedKeys.v03522, EN.Certificate.DegreeTransfer.P002.m0835), (EN.Certificate.SharedKeys.v03615, EN.Certificate.DegreeTransfer.P002.m0822), (EN.Certificate.SharedKeys.v03711, EN.Certificate.DegreeTransfer.P002.m0834)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01672 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-290615) 33554432, #[(⟨5, 63, 4, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 4, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01677, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v04203, EN.Certificate.DegreeTransfer.P002.m0782), (EN.Certificate.SharedKeys.v04441, EN.Certificate.DegreeTransfer.P002.m0783), (EN.Certificate.SharedKeys.v05801, EN.Certificate.DegreeTransfer.P002.m0784), (EN.Certificate.SharedKeys.v06972, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v05815, EN.Certificate.DegreeTransfer.P002.m0786), (EN.Certificate.SharedKeys.v06998, EN.Certificate.DegreeTransfer.P002.m0787), (EN.Certificate.SharedKeys.v08527, EN.Certificate.DegreeTransfer.P002.m0815), (EN.Certificate.SharedKeys.v09474, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v07390, EN.Certificate.DegreeTransfer.P002.m0790), (EN.Certificate.SharedKeys.v08047, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v10184, EN.Certificate.DegreeTransfer.P002.m0792), (EN.Certificate.SharedKeys.v10897, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v10210, EN.Certificate.DegreeTransfer.P002.m0794), (EN.Certificate.SharedKeys.v10923, EN.Certificate.DegreeTransfer.P002.m0795), (EN.Certificate.SharedKeys.v11474, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11755, EN.Certificate.DegreeTransfer.P005.m1851)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01672 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-470143) 33554432, #[(⟨5, 63, 4, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 4, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 247, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01676, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v04277, EN.Certificate.DegreeTransfer.P002.m0818), (EN.Certificate.SharedKeys.v04441, EN.Certificate.DegreeTransfer.P002.m0783), (EN.Certificate.SharedKeys.v06591, EN.Certificate.DegreeTransfer.P002.m0799), (EN.Certificate.SharedKeys.v06972, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v06640, EN.Certificate.DegreeTransfer.P002.m0800), (EN.Certificate.SharedKeys.v06998, EN.Certificate.DegreeTransfer.P002.m0787), (EN.Certificate.SharedKeys.v09324, EN.Certificate.DegreeTransfer.P002.m0801), (EN.Certificate.SharedKeys.v09474, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v07683, EN.Certificate.DegreeTransfer.P002.m0819), (EN.Certificate.SharedKeys.v08047, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v10662, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10897, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v10690, EN.Certificate.DegreeTransfer.P002.m0804), (EN.Certificate.SharedKeys.v10923, EN.Certificate.DegreeTransfer.P002.m0795), (EN.Certificate.SharedKeys.v11600, EN.Certificate.DegreeTransfer.P005.m1852), (EN.Certificate.SharedKeys.v11755, EN.Certificate.DegreeTransfer.P005.m1851)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01672 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (93693) 33554432, #[(⟨5, 63, 4, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 4, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01675, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v05373, EN.Certificate.DegreeTransfer.P002.m0807), (EN.Certificate.SharedKeys.v05801, EN.Certificate.DegreeTransfer.P002.m0784), (EN.Certificate.SharedKeys.v06591, EN.Certificate.DegreeTransfer.P002.m0799), (EN.Certificate.SharedKeys.v06972, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v08444, EN.Certificate.DegreeTransfer.P002.m0808), (EN.Certificate.SharedKeys.v08527, EN.Certificate.DegreeTransfer.P002.m0815), (EN.Certificate.SharedKeys.v09324, EN.Certificate.DegreeTransfer.P002.m0801), (EN.Certificate.SharedKeys.v09474, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v09987, EN.Certificate.DegreeTransfer.P002.m0809), (EN.Certificate.SharedKeys.v10184, EN.Certificate.DegreeTransfer.P002.m0792), (EN.Certificate.SharedKeys.v10662, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10897, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v11249, EN.Certificate.DegreeTransfer.P002.m0810), (EN.Certificate.SharedKeys.v11474, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11600, EN.Certificate.DegreeTransfer.P005.m1852), (EN.Certificate.SharedKeys.v11755, EN.Certificate.DegreeTransfer.P005.m1851)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01672 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1153) 2097152, #[(⟨5, 63, 4, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 4, 4, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 695, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01674, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v05408, EN.Certificate.DegreeTransfer.P002.m0816), (EN.Certificate.SharedKeys.v05815, EN.Certificate.DegreeTransfer.P002.m0786), (EN.Certificate.SharedKeys.v06640, EN.Certificate.DegreeTransfer.P002.m0800), (EN.Certificate.SharedKeys.v06998, EN.Certificate.DegreeTransfer.P002.m0787), (EN.Certificate.SharedKeys.v08444, EN.Certificate.DegreeTransfer.P002.m0808), (EN.Certificate.SharedKeys.v08527, EN.Certificate.DegreeTransfer.P002.m0815), (EN.Certificate.SharedKeys.v09324, EN.Certificate.DegreeTransfer.P002.m0801), (EN.Certificate.SharedKeys.v09474, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v10015, EN.Certificate.DegreeTransfer.P002.m0812), (EN.Certificate.SharedKeys.v10210, EN.Certificate.DegreeTransfer.P002.m0794), (EN.Certificate.SharedKeys.v10690, EN.Certificate.DegreeTransfer.P002.m0804), (EN.Certificate.SharedKeys.v10923, EN.Certificate.DegreeTransfer.P002.m0795), (EN.Certificate.SharedKeys.v11249, EN.Certificate.DegreeTransfer.P002.m0810), (EN.Certificate.SharedKeys.v11474, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11600, EN.Certificate.DegreeTransfer.P005.m1852), (EN.Certificate.SharedKeys.v11755, EN.Certificate.DegreeTransfer.P005.m1851)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01672 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-717405) 33554432, #[(⟨5, 63, 4, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 4, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 923, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01673, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v07195, EN.Certificate.DegreeTransfer.P002.m0811), (EN.Certificate.SharedKeys.v07390, EN.Certificate.DegreeTransfer.P002.m0790), (EN.Certificate.SharedKeys.v07683, EN.Certificate.DegreeTransfer.P002.m0819), (EN.Certificate.SharedKeys.v08047, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v09987, EN.Certificate.DegreeTransfer.P002.m0809), (EN.Certificate.SharedKeys.v10184, EN.Certificate.DegreeTransfer.P002.m0792), (EN.Certificate.SharedKeys.v10662, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10897, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v10015, EN.Certificate.DegreeTransfer.P002.m0812), (EN.Certificate.SharedKeys.v10210, EN.Certificate.DegreeTransfer.P002.m0794), (EN.Certificate.SharedKeys.v10690, EN.Certificate.DegreeTransfer.P002.m0804), (EN.Certificate.SharedKeys.v10923, EN.Certificate.DegreeTransfer.P002.m0795), (EN.Certificate.SharedKeys.v11249, EN.Certificate.DegreeTransfer.P002.m0810), (EN.Certificate.SharedKeys.v11474, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11600, EN.Certificate.DegreeTransfer.P005.m1852), (EN.Certificate.SharedKeys.v11755, EN.Certificate.DegreeTransfer.P005.m1851)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04198 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (739) 262144, #[(⟨6, 127, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 127, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 255, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 511, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6591, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2943, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6847, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6911, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6847, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6911, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7103, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7743, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7807, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04203, EN.Certificate.DegreeTransfer.P002.m0782), (EN.Certificate.SharedKeys.v16013, EN.Certificate.DegreeTransfer.P005.m1771), (EN.Certificate.SharedKeys.v16087, EN.Certificate.DegreeTransfer.P005.m1772), (EN.Certificate.SharedKeys.v16394, EN.Certificate.DegreeTransfer.P005.m1773), (EN.Certificate.SharedKeys.v16666, EN.Certificate.DegreeTransfer.P005.m1774), (EN.Certificate.SharedKeys.v16396, EN.Certificate.DegreeTransfer.P005.m1775), (EN.Certificate.SharedKeys.v16670, EN.Certificate.DegreeTransfer.P005.m1776), (EN.Certificate.SharedKeys.v17729, EN.Certificate.DegreeTransfer.P005.m1833), (EN.Certificate.SharedKeys.v17914, EN.Certificate.DegreeTransfer.P005.m1778), (EN.Certificate.SharedKeys.v16855, EN.Certificate.DegreeTransfer.P005.m1779), (EN.Certificate.SharedKeys.v17232, EN.Certificate.DegreeTransfer.P005.m1780), (EN.Certificate.SharedKeys.v18368, EN.Certificate.DegreeTransfer.P005.m1781), (EN.Certificate.SharedKeys.v18823, EN.Certificate.DegreeTransfer.P005.m1782), (EN.Certificate.SharedKeys.v18372, EN.Certificate.DegreeTransfer.P005.m1783), (EN.Certificate.SharedKeys.v18827, EN.Certificate.DegreeTransfer.P005.m1784), (EN.Certificate.SharedKeys.v19333, EN.Certificate.DegreeTransfer.P005.m1785), (EN.Certificate.SharedKeys.v19893, EN.Certificate.DegreeTransfer.P005.m1786), (EN.Certificate.SharedKeys.v16855, EN.Certificate.DegreeTransfer.P005.m1787), (EN.Certificate.SharedKeys.v17232, EN.Certificate.DegreeTransfer.P005.m1788), (EN.Certificate.SharedKeys.v18368, EN.Certificate.DegreeTransfer.P005.m1789), (EN.Certificate.SharedKeys.v18823, EN.Certificate.DegreeTransfer.P005.m1790), (EN.Certificate.SharedKeys.v18372, EN.Certificate.DegreeTransfer.P005.m1791), (EN.Certificate.SharedKeys.v18827, EN.Certificate.DegreeTransfer.P005.m1792), (EN.Certificate.SharedKeys.v19333, EN.Certificate.DegreeTransfer.P005.m1793), (EN.Certificate.SharedKeys.v19893, EN.Certificate.DegreeTransfer.P005.m1794), (EN.Certificate.SharedKeys.v19937, EN.Certificate.DegreeTransfer.P005.m1795), (EN.Certificate.SharedKeys.v19995, EN.Certificate.DegreeTransfer.P005.m1796), (EN.Certificate.SharedKeys.v20359, EN.Certificate.DegreeTransfer.P005.m1797), (EN.Certificate.SharedKeys.v20653, EN.Certificate.DegreeTransfer.P005.m1798), (EN.Certificate.SharedKeys.v20361, EN.Certificate.DegreeTransfer.P005.m1799), (EN.Certificate.SharedKeys.v20655, EN.Certificate.DegreeTransfer.P005.m1800), (EN.Certificate.SharedKeys.v20755, EN.Certificate.DegreeTransfer.P005.m1801), (EN.Certificate.SharedKeys.v20804, EN.Certificate.DegreeTransfer.P005.m1802)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.DegreeTransfer.Extensions.x4_127_0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04198 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1053883) 67108864, #[(⟨6, 127, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 127, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 503, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 511, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2943, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6911, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6911, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7166, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7805, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7807, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04202, EN.Certificate.DegreeTransfer.P002.m0782), (EN.Certificate.SharedKeys.v16061, EN.Certificate.DegreeTransfer.P005.m1803), (EN.Certificate.SharedKeys.v16087, EN.Certificate.DegreeTransfer.P005.m1772), (EN.Certificate.SharedKeys.v16606, EN.Certificate.DegreeTransfer.P005.m1804), (EN.Certificate.SharedKeys.v16666, EN.Certificate.DegreeTransfer.P005.m1774), (EN.Certificate.SharedKeys.v16613, EN.Certificate.DegreeTransfer.P005.m1805), (EN.Certificate.SharedKeys.v16670, EN.Certificate.DegreeTransfer.P005.m1776), (EN.Certificate.SharedKeys.v17889, EN.Certificate.DegreeTransfer.P005.m1806), (EN.Certificate.SharedKeys.v17914, EN.Certificate.DegreeTransfer.P005.m1778), (EN.Certificate.SharedKeys.v17162, EN.Certificate.DegreeTransfer.P005.m1807), (EN.Certificate.SharedKeys.v17232, EN.Certificate.DegreeTransfer.P005.m1780), (EN.Certificate.SharedKeys.v18781, EN.Certificate.DegreeTransfer.P005.m1808), (EN.Certificate.SharedKeys.v18823, EN.Certificate.DegreeTransfer.P005.m1782), (EN.Certificate.SharedKeys.v18785, EN.Certificate.DegreeTransfer.P005.m1809), (EN.Certificate.SharedKeys.v18827, EN.Certificate.DegreeTransfer.P005.m1784), (EN.Certificate.SharedKeys.v19842, EN.Certificate.DegreeTransfer.P005.m1810), (EN.Certificate.SharedKeys.v19893, EN.Certificate.DegreeTransfer.P005.m1786), (EN.Certificate.SharedKeys.v17162, EN.Certificate.DegreeTransfer.P005.m1811), (EN.Certificate.SharedKeys.v17232, EN.Certificate.DegreeTransfer.P005.m1788), (EN.Certificate.SharedKeys.v18781, EN.Certificate.DegreeTransfer.P005.m1812), (EN.Certificate.SharedKeys.v18823, EN.Certificate.DegreeTransfer.P005.m1790), (EN.Certificate.SharedKeys.v18785, EN.Certificate.DegreeTransfer.P005.m1813), (EN.Certificate.SharedKeys.v18827, EN.Certificate.DegreeTransfer.P005.m1792), (EN.Certificate.SharedKeys.v19842, EN.Certificate.DegreeTransfer.P005.m1814), (EN.Certificate.SharedKeys.v19893, EN.Certificate.DegreeTransfer.P005.m1794), (EN.Certificate.SharedKeys.v19974, EN.Certificate.DegreeTransfer.P005.m1815), (EN.Certificate.SharedKeys.v19995, EN.Certificate.DegreeTransfer.P005.m1796), (EN.Certificate.SharedKeys.v20595, EN.Certificate.DegreeTransfer.P005.m1816), (EN.Certificate.SharedKeys.v20653, EN.Certificate.DegreeTransfer.P005.m1798), (EN.Certificate.SharedKeys.v20597, EN.Certificate.DegreeTransfer.P005.m1817), (EN.Certificate.SharedKeys.v20655, EN.Certificate.DegreeTransfer.P005.m1800), (EN.Certificate.SharedKeys.v20777, EN.Certificate.DegreeTransfer.P005.m1818), (EN.Certificate.SharedKeys.v20804, EN.Certificate.DegreeTransfer.P005.m1802)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.DegreeTransfer.Extensions.x4_127_1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04198 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-31307) 67108864, #[(⟨6, 127, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 127, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2423, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6591, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6847, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6911, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7102, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7103, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7166, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7870, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04201, EN.Certificate.DegreeTransfer.P002.m0782), (EN.Certificate.SharedKeys.v16327, EN.Certificate.DegreeTransfer.P005.m1820), (EN.Certificate.SharedKeys.v16394, EN.Certificate.DegreeTransfer.P005.m1773), (EN.Certificate.SharedKeys.v16606, EN.Certificate.DegreeTransfer.P005.m1804), (EN.Certificate.SharedKeys.v16666, EN.Certificate.DegreeTransfer.P005.m1774), (EN.Certificate.SharedKeys.v17714, EN.Certificate.DegreeTransfer.P005.m1821), (EN.Certificate.SharedKeys.v17729, EN.Certificate.DegreeTransfer.P005.m1833), (EN.Certificate.SharedKeys.v17889, EN.Certificate.DegreeTransfer.P005.m1806), (EN.Certificate.SharedKeys.v17914, EN.Certificate.DegreeTransfer.P005.m1778), (EN.Certificate.SharedKeys.v18333, EN.Certificate.DegreeTransfer.P005.m1822), (EN.Certificate.SharedKeys.v18368, EN.Certificate.DegreeTransfer.P005.m1781), (EN.Certificate.SharedKeys.v18781, EN.Certificate.DegreeTransfer.P005.m1808), (EN.Certificate.SharedKeys.v18823, EN.Certificate.DegreeTransfer.P005.m1782), (EN.Certificate.SharedKeys.v19291, EN.Certificate.DegreeTransfer.P005.m1823), (EN.Certificate.SharedKeys.v19333, EN.Certificate.DegreeTransfer.P005.m1785), (EN.Certificate.SharedKeys.v19842, EN.Certificate.DegreeTransfer.P005.m1810), (EN.Certificate.SharedKeys.v19893, EN.Certificate.DegreeTransfer.P005.m1786), (EN.Certificate.SharedKeys.v18333, EN.Certificate.DegreeTransfer.P005.m1824), (EN.Certificate.SharedKeys.v18368, EN.Certificate.DegreeTransfer.P005.m1789), (EN.Certificate.SharedKeys.v18781, EN.Certificate.DegreeTransfer.P005.m1812), (EN.Certificate.SharedKeys.v18823, EN.Certificate.DegreeTransfer.P005.m1790), (EN.Certificate.SharedKeys.v19291, EN.Certificate.DegreeTransfer.P005.m1825), (EN.Certificate.SharedKeys.v19333, EN.Certificate.DegreeTransfer.P005.m1793), (EN.Certificate.SharedKeys.v19842, EN.Certificate.DegreeTransfer.P005.m1814), (EN.Certificate.SharedKeys.v19893, EN.Certificate.DegreeTransfer.P005.m1794), (EN.Certificate.SharedKeys.v20311, EN.Certificate.DegreeTransfer.P005.m1826), (EN.Certificate.SharedKeys.v20359, EN.Certificate.DegreeTransfer.P005.m1797), (EN.Certificate.SharedKeys.v20595, EN.Certificate.DegreeTransfer.P005.m1816), (EN.Certificate.SharedKeys.v20653, EN.Certificate.DegreeTransfer.P005.m1798), (EN.Certificate.SharedKeys.v20718, EN.Certificate.DegreeTransfer.P005.m1827), (EN.Certificate.SharedKeys.v20755, EN.Certificate.DegreeTransfer.P005.m1801), (EN.Certificate.SharedKeys.v20777, EN.Certificate.DegreeTransfer.P005.m1818), (EN.Certificate.SharedKeys.v20804, EN.Certificate.DegreeTransfer.P005.m1802)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.DegreeTransfer.Extensions.x4_127_2 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 2 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

noncomputable def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15]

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

end EN.Certificate.ReplayDegreeRows.Rows02752
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02768

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04198 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-345825) 33554432, #[(⟨6, 127, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 127, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2423, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6591, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6847, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6911, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7102, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7103, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7166, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7870, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04200, EN.Certificate.DegreeTransfer.P002.m0782), (EN.Certificate.SharedKeys.v16332, EN.Certificate.DegreeTransfer.P005.m1834), (EN.Certificate.SharedKeys.v16396, EN.Certificate.DegreeTransfer.P005.m1775), (EN.Certificate.SharedKeys.v16613, EN.Certificate.DegreeTransfer.P005.m1805), (EN.Certificate.SharedKeys.v16670, EN.Certificate.DegreeTransfer.P005.m1776), (EN.Certificate.SharedKeys.v17714, EN.Certificate.DegreeTransfer.P005.m1821), (EN.Certificate.SharedKeys.v17729, EN.Certificate.DegreeTransfer.P005.m1833), (EN.Certificate.SharedKeys.v17889, EN.Certificate.DegreeTransfer.P005.m1806), (EN.Certificate.SharedKeys.v17914, EN.Certificate.DegreeTransfer.P005.m1778), (EN.Certificate.SharedKeys.v18337, EN.Certificate.DegreeTransfer.P005.m1830), (EN.Certificate.SharedKeys.v18372, EN.Certificate.DegreeTransfer.P005.m1783), (EN.Certificate.SharedKeys.v18785, EN.Certificate.DegreeTransfer.P005.m1809), (EN.Certificate.SharedKeys.v18827, EN.Certificate.DegreeTransfer.P005.m1784), (EN.Certificate.SharedKeys.v19291, EN.Certificate.DegreeTransfer.P005.m1823), (EN.Certificate.SharedKeys.v19333, EN.Certificate.DegreeTransfer.P005.m1785), (EN.Certificate.SharedKeys.v19842, EN.Certificate.DegreeTransfer.P005.m1810), (EN.Certificate.SharedKeys.v19893, EN.Certificate.DegreeTransfer.P005.m1786), (EN.Certificate.SharedKeys.v18337, EN.Certificate.DegreeTransfer.P005.m1835), (EN.Certificate.SharedKeys.v18372, EN.Certificate.DegreeTransfer.P005.m1791), (EN.Certificate.SharedKeys.v18785, EN.Certificate.DegreeTransfer.P005.m1813), (EN.Certificate.SharedKeys.v18827, EN.Certificate.DegreeTransfer.P005.m1792), (EN.Certificate.SharedKeys.v19291, EN.Certificate.DegreeTransfer.P005.m1825), (EN.Certificate.SharedKeys.v19333, EN.Certificate.DegreeTransfer.P005.m1793), (EN.Certificate.SharedKeys.v19842, EN.Certificate.DegreeTransfer.P005.m1814), (EN.Certificate.SharedKeys.v19893, EN.Certificate.DegreeTransfer.P005.m1794), (EN.Certificate.SharedKeys.v20313, EN.Certificate.DegreeTransfer.P005.m1832), (EN.Certificate.SharedKeys.v20361, EN.Certificate.DegreeTransfer.P005.m1799), (EN.Certificate.SharedKeys.v20597, EN.Certificate.DegreeTransfer.P005.m1817), (EN.Certificate.SharedKeys.v20655, EN.Certificate.DegreeTransfer.P005.m1800), (EN.Certificate.SharedKeys.v20718, EN.Certificate.DegreeTransfer.P005.m1827), (EN.Certificate.SharedKeys.v20755, EN.Certificate.DegreeTransfer.P005.m1801), (EN.Certificate.SharedKeys.v20777, EN.Certificate.DegreeTransfer.P005.m1818), (EN.Certificate.SharedKeys.v20804, EN.Certificate.DegreeTransfer.P005.m1802)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.DegreeTransfer.Extensions.x4_127_3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04198 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (350761) 67108864, #[(⟨6, 127, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 127, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2875, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7743, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7807, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04199, EN.Certificate.DegreeTransfer.P005.m1828), (EN.Certificate.SharedKeys.v16811, EN.Certificate.DegreeTransfer.P005.m1829), (EN.Certificate.SharedKeys.v16855, EN.Certificate.DegreeTransfer.P005.m1779), (EN.Certificate.SharedKeys.v17162, EN.Certificate.DegreeTransfer.P005.m1807), (EN.Certificate.SharedKeys.v17232, EN.Certificate.DegreeTransfer.P005.m1780), (EN.Certificate.SharedKeys.v18333, EN.Certificate.DegreeTransfer.P005.m1822), (EN.Certificate.SharedKeys.v18368, EN.Certificate.DegreeTransfer.P005.m1781), (EN.Certificate.SharedKeys.v18781, EN.Certificate.DegreeTransfer.P005.m1808), (EN.Certificate.SharedKeys.v18823, EN.Certificate.DegreeTransfer.P005.m1782), (EN.Certificate.SharedKeys.v18337, EN.Certificate.DegreeTransfer.P005.m1830), (EN.Certificate.SharedKeys.v18372, EN.Certificate.DegreeTransfer.P005.m1783), (EN.Certificate.SharedKeys.v18785, EN.Certificate.DegreeTransfer.P005.m1809), (EN.Certificate.SharedKeys.v18827, EN.Certificate.DegreeTransfer.P005.m1784), (EN.Certificate.SharedKeys.v19291, EN.Certificate.DegreeTransfer.P005.m1823), (EN.Certificate.SharedKeys.v19333, EN.Certificate.DegreeTransfer.P005.m1785), (EN.Certificate.SharedKeys.v19842, EN.Certificate.DegreeTransfer.P005.m1810), (EN.Certificate.SharedKeys.v19893, EN.Certificate.DegreeTransfer.P005.m1786), (EN.Certificate.SharedKeys.v19920, EN.Certificate.DegreeTransfer.P005.m1831), (EN.Certificate.SharedKeys.v19937, EN.Certificate.DegreeTransfer.P005.m1795), (EN.Certificate.SharedKeys.v19974, EN.Certificate.DegreeTransfer.P005.m1815), (EN.Certificate.SharedKeys.v19995, EN.Certificate.DegreeTransfer.P005.m1796), (EN.Certificate.SharedKeys.v20311, EN.Certificate.DegreeTransfer.P005.m1826), (EN.Certificate.SharedKeys.v20359, EN.Certificate.DegreeTransfer.P005.m1797), (EN.Certificate.SharedKeys.v20595, EN.Certificate.DegreeTransfer.P005.m1816), (EN.Certificate.SharedKeys.v20653, EN.Certificate.DegreeTransfer.P005.m1798), (EN.Certificate.SharedKeys.v20313, EN.Certificate.DegreeTransfer.P005.m1832), (EN.Certificate.SharedKeys.v20361, EN.Certificate.DegreeTransfer.P005.m1799), (EN.Certificate.SharedKeys.v20597, EN.Certificate.DegreeTransfer.P005.m1817), (EN.Certificate.SharedKeys.v20655, EN.Certificate.DegreeTransfer.P005.m1800), (EN.Certificate.SharedKeys.v20718, EN.Certificate.DegreeTransfer.P005.m1827), (EN.Certificate.SharedKeys.v20755, EN.Certificate.DegreeTransfer.P005.m1801), (EN.Certificate.SharedKeys.v20777, EN.Certificate.DegreeTransfer.P005.m1818), (EN.Certificate.SharedKeys.v20804, EN.Certificate.DegreeTransfer.P005.m1802)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.DegreeTransfer.Extensions.x4_127_4 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (350761) 67108864, #[(⟨6, 127, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 127, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2875, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7743, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7807, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00620 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-4225951) 67108864, #[(⟨4, 31, 1, 2, #[0, 2, 0, 0]⟩, 1), (⟨4, 31, 1, 2, #[0, 3, 0, 0]⟩, -1), (⟨5, 63, 4, 5, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 2, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 223, 4, 6, #[2, 0, 0, 0, 0]⟩, -2), (⟨5, 255, 1, 3, #[0, 2, 0, 0, 0]⟩, -2), (⟨5, 495, 5, 6, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 511, 2, 3, #[0, 0, 2, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00622, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v01693, EN.Certificate.DegreeTransfer.P002.m0768), (EN.Certificate.SharedKeys.v01801, EN.Certificate.DegreeTransfer.P002.m0769), (EN.Certificate.SharedKeys.v03054, EN.Certificate.DegreeTransfer.P002.m0770), (EN.Certificate.SharedKeys.v03386, EN.Certificate.DegreeTransfer.P002.m0771), (EN.Certificate.SharedKeys.v03054, EN.Certificate.DegreeTransfer.P002.m0772), (EN.Certificate.SharedKeys.v03386, EN.Certificate.DegreeTransfer.P002.m0773), (EN.Certificate.SharedKeys.v03631, EN.Certificate.DegreeTransfer.P002.m0774), (EN.Certificate.SharedKeys.v03724, EN.Certificate.DegreeTransfer.P002.m0834)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00620 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-275115) 16777216, #[(⟨4, 31, 1, 2, #[0, 2, 0, 0]⟩, 1), (⟨4, 31, 1, 2, #[1, 2, 0, 0]⟩, -1), (⟨5, 63, 1, 2, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 2, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 2, #[0, 0, 2, 0, 0]⟩, -2), (⟨5, 255, 1, 3, #[0, 2, 0, 0, 0]⟩, -2), (⟨5, 495, 0, 1, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 511, 2, 3, #[0, 0, 2, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00629, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v01551, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v01801, EN.Certificate.DegreeTransfer.P002.m0769), (EN.Certificate.SharedKeys.v02828, EN.Certificate.DegreeTransfer.P002.m0817), (EN.Certificate.SharedKeys.v03386, EN.Certificate.DegreeTransfer.P002.m0771), (EN.Certificate.SharedKeys.v02828, EN.Certificate.DegreeTransfer.P002.m0820), (EN.Certificate.SharedKeys.v03386, EN.Certificate.DegreeTransfer.P002.m0773), (EN.Certificate.SharedKeys.v03538, EN.Certificate.DegreeTransfer.P002.m0835), (EN.Certificate.SharedKeys.v03724, EN.Certificate.DegreeTransfer.P002.m0834)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00620 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-658463) 67108864, #[(⟨4, 31, 1, 2, #[0, 2, 0, 0]⟩, 1), (⟨4, 31, 1, 2, #[0, 2, 0, 1]⟩, -1), (⟨5, 187, 0, 5, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 223, 4, 6, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 2, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 255, 1, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 4, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 495, 5, 6, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 1, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 511, 2, 3, #[0, 0, 2, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00621, EN.Certificate.DegreeTransfer.P001.m0604), (EN.Certificate.SharedKeys.v02116, EN.Certificate.DegreeTransfer.P002.m0780), (EN.Certificate.SharedKeys.v02828, EN.Certificate.DegreeTransfer.P002.m0817), (EN.Certificate.SharedKeys.v03054, EN.Certificate.DegreeTransfer.P002.m0770), (EN.Certificate.SharedKeys.v03386, EN.Certificate.DegreeTransfer.P002.m0771), (EN.Certificate.SharedKeys.v03152, EN.Certificate.DegreeTransfer.P002.m0781), (EN.Certificate.SharedKeys.v03538, EN.Certificate.DegreeTransfer.P002.m0835), (EN.Certificate.SharedKeys.v03631, EN.Certificate.DegreeTransfer.P002.m0774), (EN.Certificate.SharedKeys.v03724, EN.Certificate.DegreeTransfer.P002.m0834)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-658463) 67108864, #[(⟨4, 31, 1, 2, #[0, 2, 0, 0]⟩, 1), (⟨4, 31, 1, 2, #[0, 2, 0, 1]⟩, -1), (⟨5, 187, 0, 5, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 223, 4, 6, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 2, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 255, 1, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 4, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 495, 5, 6, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 1, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 511, 2, 3, #[0, 0, 2, 0, 0]⟩, -1)]⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01689 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-494837) 16777216, #[(⟨5, 63, 4, 5, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 4, 5, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 767, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1759, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 7, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 8, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1919, 6, 8, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 9, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01693, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v04208, EN.Certificate.DegreeTransfer.P002.m0782), (EN.Certificate.SharedKeys.v04447, EN.Certificate.DegreeTransfer.P002.m0783), (EN.Certificate.SharedKeys.v05808, EN.Certificate.DegreeTransfer.P002.m0784), (EN.Certificate.SharedKeys.v06985, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v05808, EN.Certificate.DegreeTransfer.P002.m0786), (EN.Certificate.SharedKeys.v06985, EN.Certificate.DegreeTransfer.P002.m0787), (EN.Certificate.SharedKeys.v08533, EN.Certificate.DegreeTransfer.P002.m0788), (EN.Certificate.SharedKeys.v09480, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v07395, EN.Certificate.DegreeTransfer.P002.m0790), (EN.Certificate.SharedKeys.v08053, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v10191, EN.Certificate.DegreeTransfer.P002.m0792), (EN.Certificate.SharedKeys.v10904, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v10191, EN.Certificate.DegreeTransfer.P002.m0794), (EN.Certificate.SharedKeys.v10904, EN.Certificate.DegreeTransfer.P002.m0795), (EN.Certificate.SharedKeys.v11480, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11760, EN.Certificate.DegreeTransfer.P005.m1851)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01689 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-86857) 67108864, #[(⟨5, 63, 4, 5, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 4, 5, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 247, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 767, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1789, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 8, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1919, 6, 8, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01692, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v04283, EN.Certificate.DegreeTransfer.P002.m0818), (EN.Certificate.SharedKeys.v04447, EN.Certificate.DegreeTransfer.P002.m0783), (EN.Certificate.SharedKeys.v06605, EN.Certificate.DegreeTransfer.P002.m0799), (EN.Certificate.SharedKeys.v06985, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v06605, EN.Certificate.DegreeTransfer.P002.m0800), (EN.Certificate.SharedKeys.v06985, EN.Certificate.DegreeTransfer.P002.m0787), (EN.Certificate.SharedKeys.v09330, EN.Certificate.DegreeTransfer.P002.m0801), (EN.Certificate.SharedKeys.v09480, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v07689, EN.Certificate.DegreeTransfer.P002.m0819), (EN.Certificate.SharedKeys.v08053, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v10669, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10904, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v10669, EN.Certificate.DegreeTransfer.P002.m0804), (EN.Certificate.SharedKeys.v10904, EN.Certificate.DegreeTransfer.P002.m0795), (EN.Certificate.SharedKeys.v11605, EN.Certificate.DegreeTransfer.P005.m1852), (EN.Certificate.SharedKeys.v11760, EN.Certificate.DegreeTransfer.P005.m1851)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01689 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-422857) 67108864, #[(⟨5, 63, 4, 5, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 4, 5, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 695, 5, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 6, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 9, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01691, EN.Certificate.DegreeTransfer.P002.m0806), (EN.Certificate.SharedKeys.v05387, EN.Certificate.DegreeTransfer.P002.m0807), (EN.Certificate.SharedKeys.v05808, EN.Certificate.DegreeTransfer.P002.m0784), (EN.Certificate.SharedKeys.v06605, EN.Certificate.DegreeTransfer.P002.m0799), (EN.Certificate.SharedKeys.v06985, EN.Certificate.DegreeTransfer.P002.m0785), (EN.Certificate.SharedKeys.v08457, EN.Certificate.DegreeTransfer.P002.m0808), (EN.Certificate.SharedKeys.v08533, EN.Certificate.DegreeTransfer.P002.m0788), (EN.Certificate.SharedKeys.v09330, EN.Certificate.DegreeTransfer.P002.m0801), (EN.Certificate.SharedKeys.v09480, EN.Certificate.DegreeTransfer.P002.m0789), (EN.Certificate.SharedKeys.v09994, EN.Certificate.DegreeTransfer.P002.m0809), (EN.Certificate.SharedKeys.v10191, EN.Certificate.DegreeTransfer.P002.m0792), (EN.Certificate.SharedKeys.v10669, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10904, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v11255, EN.Certificate.DegreeTransfer.P002.m0810), (EN.Certificate.SharedKeys.v11480, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11605, EN.Certificate.DegreeTransfer.P005.m1852), (EN.Certificate.SharedKeys.v11760, EN.Certificate.DegreeTransfer.P005.m1851)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (-422857) 67108864, #[(⟨5, 63, 4, 5, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 4, 5, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 695, 5, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 6, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 9, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01689 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1285075) 67108864, #[(⟨5, 63, 4, 5, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 4, 5, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 923, 7, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 7, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 8, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1887, 6, 8, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1917, 6, 8, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1919, 6, 8, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 9, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01690, EN.Certificate.DegreeTransfer.P002.m0776), (EN.Certificate.SharedKeys.v07201, EN.Certificate.DegreeTransfer.P002.m0811), (EN.Certificate.SharedKeys.v07395, EN.Certificate.DegreeTransfer.P002.m0790), (EN.Certificate.SharedKeys.v07689, EN.Certificate.DegreeTransfer.P002.m0819), (EN.Certificate.SharedKeys.v08053, EN.Certificate.DegreeTransfer.P002.m0791), (EN.Certificate.SharedKeys.v09994, EN.Certificate.DegreeTransfer.P002.m0809), (EN.Certificate.SharedKeys.v10191, EN.Certificate.DegreeTransfer.P002.m0792), (EN.Certificate.SharedKeys.v10669, EN.Certificate.DegreeTransfer.P002.m0803), (EN.Certificate.SharedKeys.v10904, EN.Certificate.DegreeTransfer.P002.m0793), (EN.Certificate.SharedKeys.v09994, EN.Certificate.DegreeTransfer.P002.m0812), (EN.Certificate.SharedKeys.v10191, EN.Certificate.DegreeTransfer.P002.m0794), (EN.Certificate.SharedKeys.v10669, EN.Certificate.DegreeTransfer.P002.m0804), (EN.Certificate.SharedKeys.v10904, EN.Certificate.DegreeTransfer.P002.m0795), (EN.Certificate.SharedKeys.v11255, EN.Certificate.DegreeTransfer.P002.m0810), (EN.Certificate.SharedKeys.v11480, EN.Certificate.DegreeTransfer.P002.m0796), (EN.Certificate.SharedKeys.v11605, EN.Certificate.DegreeTransfer.P005.m1852), (EN.Certificate.SharedKeys.v11760, EN.Certificate.DegreeTransfer.P005.m1851)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04204 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1495015) 67108864, #[(⟨6, 127, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 127, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 255, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 511, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2559, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6591, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2943, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6847, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 6911, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 7103, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7743, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7807, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7935, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8127, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04208, EN.Certificate.DegreeTransfer.P002.m0782), (EN.Certificate.SharedKeys.v16014, EN.Certificate.DegreeTransfer.P005.m1771), (EN.Certificate.SharedKeys.v16088, EN.Certificate.DegreeTransfer.P005.m1772), (EN.Certificate.SharedKeys.v16395, EN.Certificate.DegreeTransfer.P005.m1773), (EN.Certificate.SharedKeys.v16668, EN.Certificate.DegreeTransfer.P005.m1774), (EN.Certificate.SharedKeys.v16395, EN.Certificate.DegreeTransfer.P005.m1775), (EN.Certificate.SharedKeys.v16668, EN.Certificate.DegreeTransfer.P005.m1776), (EN.Certificate.SharedKeys.v17730, EN.Certificate.DegreeTransfer.P005.m1777), (EN.Certificate.SharedKeys.v17915, EN.Certificate.DegreeTransfer.P005.m1778), (EN.Certificate.SharedKeys.v16856, EN.Certificate.DegreeTransfer.P005.m1779), (EN.Certificate.SharedKeys.v17233, EN.Certificate.DegreeTransfer.P005.m1780), (EN.Certificate.SharedKeys.v18369, EN.Certificate.DegreeTransfer.P005.m1781), (EN.Certificate.SharedKeys.v18824, EN.Certificate.DegreeTransfer.P005.m1782), (EN.Certificate.SharedKeys.v18369, EN.Certificate.DegreeTransfer.P005.m1783), (EN.Certificate.SharedKeys.v18824, EN.Certificate.DegreeTransfer.P005.m1784), (EN.Certificate.SharedKeys.v19334, EN.Certificate.DegreeTransfer.P005.m1785), (EN.Certificate.SharedKeys.v19894, EN.Certificate.DegreeTransfer.P005.m1786), (EN.Certificate.SharedKeys.v16856, EN.Certificate.DegreeTransfer.P005.m1787), (EN.Certificate.SharedKeys.v17233, EN.Certificate.DegreeTransfer.P005.m1788), (EN.Certificate.SharedKeys.v18369, EN.Certificate.DegreeTransfer.P005.m1789), (EN.Certificate.SharedKeys.v18824, EN.Certificate.DegreeTransfer.P005.m1790), (EN.Certificate.SharedKeys.v18369, EN.Certificate.DegreeTransfer.P005.m1791), (EN.Certificate.SharedKeys.v18824, EN.Certificate.DegreeTransfer.P005.m1792), (EN.Certificate.SharedKeys.v19334, EN.Certificate.DegreeTransfer.P005.m1793), (EN.Certificate.SharedKeys.v19894, EN.Certificate.DegreeTransfer.P005.m1794), (EN.Certificate.SharedKeys.v19938, EN.Certificate.DegreeTransfer.P005.m1795), (EN.Certificate.SharedKeys.v19996, EN.Certificate.DegreeTransfer.P005.m1796), (EN.Certificate.SharedKeys.v20360, EN.Certificate.DegreeTransfer.P005.m1797), (EN.Certificate.SharedKeys.v20654, EN.Certificate.DegreeTransfer.P005.m1798), (EN.Certificate.SharedKeys.v20360, EN.Certificate.DegreeTransfer.P005.m1799), (EN.Certificate.SharedKeys.v20654, EN.Certificate.DegreeTransfer.P005.m1800), (EN.Certificate.SharedKeys.v20756, EN.Certificate.DegreeTransfer.P005.m1801), (EN.Certificate.SharedKeys.v20805, EN.Certificate.DegreeTransfer.P005.m1802)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.DegreeTransfer.Extensions.x4_127_0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04204 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-260615) 33554432, #[(⟨6, 127, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 127, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 503, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 511, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2559, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6653, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2943, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 6911, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 7166, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7805, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7807, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7935, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8190, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04207, EN.Certificate.DegreeTransfer.P002.m0782), (EN.Certificate.SharedKeys.v16062, EN.Certificate.DegreeTransfer.P005.m1803), (EN.Certificate.SharedKeys.v16088, EN.Certificate.DegreeTransfer.P005.m1772), (EN.Certificate.SharedKeys.v16608, EN.Certificate.DegreeTransfer.P005.m1804), (EN.Certificate.SharedKeys.v16668, EN.Certificate.DegreeTransfer.P005.m1774), (EN.Certificate.SharedKeys.v16608, EN.Certificate.DegreeTransfer.P005.m1805), (EN.Certificate.SharedKeys.v16668, EN.Certificate.DegreeTransfer.P005.m1776), (EN.Certificate.SharedKeys.v17890, EN.Certificate.DegreeTransfer.P005.m1806), (EN.Certificate.SharedKeys.v17915, EN.Certificate.DegreeTransfer.P005.m1778), (EN.Certificate.SharedKeys.v17163, EN.Certificate.DegreeTransfer.P005.m1807), (EN.Certificate.SharedKeys.v17233, EN.Certificate.DegreeTransfer.P005.m1780), (EN.Certificate.SharedKeys.v18782, EN.Certificate.DegreeTransfer.P005.m1808), (EN.Certificate.SharedKeys.v18824, EN.Certificate.DegreeTransfer.P005.m1782), (EN.Certificate.SharedKeys.v18782, EN.Certificate.DegreeTransfer.P005.m1809), (EN.Certificate.SharedKeys.v18824, EN.Certificate.DegreeTransfer.P005.m1784), (EN.Certificate.SharedKeys.v19843, EN.Certificate.DegreeTransfer.P005.m1810), (EN.Certificate.SharedKeys.v19894, EN.Certificate.DegreeTransfer.P005.m1786), (EN.Certificate.SharedKeys.v17163, EN.Certificate.DegreeTransfer.P005.m1811), (EN.Certificate.SharedKeys.v17233, EN.Certificate.DegreeTransfer.P005.m1788), (EN.Certificate.SharedKeys.v18782, EN.Certificate.DegreeTransfer.P005.m1812), (EN.Certificate.SharedKeys.v18824, EN.Certificate.DegreeTransfer.P005.m1790), (EN.Certificate.SharedKeys.v18782, EN.Certificate.DegreeTransfer.P005.m1813), (EN.Certificate.SharedKeys.v18824, EN.Certificate.DegreeTransfer.P005.m1792), (EN.Certificate.SharedKeys.v19843, EN.Certificate.DegreeTransfer.P005.m1814), (EN.Certificate.SharedKeys.v19894, EN.Certificate.DegreeTransfer.P005.m1794), (EN.Certificate.SharedKeys.v19975, EN.Certificate.DegreeTransfer.P005.m1815), (EN.Certificate.SharedKeys.v19996, EN.Certificate.DegreeTransfer.P005.m1796), (EN.Certificate.SharedKeys.v20596, EN.Certificate.DegreeTransfer.P005.m1816), (EN.Certificate.SharedKeys.v20654, EN.Certificate.DegreeTransfer.P005.m1798), (EN.Certificate.SharedKeys.v20596, EN.Certificate.DegreeTransfer.P005.m1817), (EN.Certificate.SharedKeys.v20654, EN.Certificate.DegreeTransfer.P005.m1800), (EN.Certificate.SharedKeys.v20778, EN.Certificate.DegreeTransfer.P005.m1818), (EN.Certificate.SharedKeys.v20805, EN.Certificate.DegreeTransfer.P005.m1802)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.DegreeTransfer.Extensions.x4_127_1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04204 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (57263) 33554432, #[(⟨6, 127, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 127, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2423, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6591, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6847, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6911, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7102, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7103, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7166, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7870, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04206, EN.Certificate.DegreeTransfer.P005.m1819), (EN.Certificate.SharedKeys.v16329, EN.Certificate.DegreeTransfer.P005.m1820), (EN.Certificate.SharedKeys.v16395, EN.Certificate.DegreeTransfer.P005.m1773), (EN.Certificate.SharedKeys.v16608, EN.Certificate.DegreeTransfer.P005.m1804), (EN.Certificate.SharedKeys.v16668, EN.Certificate.DegreeTransfer.P005.m1774), (EN.Certificate.SharedKeys.v17716, EN.Certificate.DegreeTransfer.P005.m1821), (EN.Certificate.SharedKeys.v17730, EN.Certificate.DegreeTransfer.P005.m1777), (EN.Certificate.SharedKeys.v17890, EN.Certificate.DegreeTransfer.P005.m1806), (EN.Certificate.SharedKeys.v17915, EN.Certificate.DegreeTransfer.P005.m1778), (EN.Certificate.SharedKeys.v18334, EN.Certificate.DegreeTransfer.P005.m1822), (EN.Certificate.SharedKeys.v18369, EN.Certificate.DegreeTransfer.P005.m1781), (EN.Certificate.SharedKeys.v18782, EN.Certificate.DegreeTransfer.P005.m1808), (EN.Certificate.SharedKeys.v18824, EN.Certificate.DegreeTransfer.P005.m1782), (EN.Certificate.SharedKeys.v19292, EN.Certificate.DegreeTransfer.P005.m1823), (EN.Certificate.SharedKeys.v19334, EN.Certificate.DegreeTransfer.P005.m1785), (EN.Certificate.SharedKeys.v19843, EN.Certificate.DegreeTransfer.P005.m1810), (EN.Certificate.SharedKeys.v19894, EN.Certificate.DegreeTransfer.P005.m1786), (EN.Certificate.SharedKeys.v18334, EN.Certificate.DegreeTransfer.P005.m1824), (EN.Certificate.SharedKeys.v18369, EN.Certificate.DegreeTransfer.P005.m1789), (EN.Certificate.SharedKeys.v18782, EN.Certificate.DegreeTransfer.P005.m1812), (EN.Certificate.SharedKeys.v18824, EN.Certificate.DegreeTransfer.P005.m1790), (EN.Certificate.SharedKeys.v19292, EN.Certificate.DegreeTransfer.P005.m1825), (EN.Certificate.SharedKeys.v19334, EN.Certificate.DegreeTransfer.P005.m1793), (EN.Certificate.SharedKeys.v19843, EN.Certificate.DegreeTransfer.P005.m1814), (EN.Certificate.SharedKeys.v19894, EN.Certificate.DegreeTransfer.P005.m1794), (EN.Certificate.SharedKeys.v20312, EN.Certificate.DegreeTransfer.P005.m1826), (EN.Certificate.SharedKeys.v20360, EN.Certificate.DegreeTransfer.P005.m1797), (EN.Certificate.SharedKeys.v20596, EN.Certificate.DegreeTransfer.P005.m1816), (EN.Certificate.SharedKeys.v20654, EN.Certificate.DegreeTransfer.P005.m1798), (EN.Certificate.SharedKeys.v20719, EN.Certificate.DegreeTransfer.P005.m1827), (EN.Certificate.SharedKeys.v20756, EN.Certificate.DegreeTransfer.P005.m1801), (EN.Certificate.SharedKeys.v20778, EN.Certificate.DegreeTransfer.P005.m1818), (EN.Certificate.SharedKeys.v20805, EN.Certificate.DegreeTransfer.P005.m1802)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.DegreeTransfer.Extensions.x4_127_2 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (57263) 33554432, #[(⟨6, 127, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 127, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2423, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6591, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6847, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6911, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7102, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7103, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7166, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7870, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  rowOK14 H w D hD

noncomputable def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15]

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

end EN.Certificate.ReplayDegreeRows.Rows02768
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02784

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04204 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-123079) 67108864, #[(⟨6, 127, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 127, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2875, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6847, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6911, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7102, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7743, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7807, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7871, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7934, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7935, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8126, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04205, EN.Certificate.DegreeTransfer.P005.m1828), (EN.Certificate.SharedKeys.v16812, EN.Certificate.DegreeTransfer.P005.m1829), (EN.Certificate.SharedKeys.v16856, EN.Certificate.DegreeTransfer.P005.m1779), (EN.Certificate.SharedKeys.v17163, EN.Certificate.DegreeTransfer.P005.m1807), (EN.Certificate.SharedKeys.v17233, EN.Certificate.DegreeTransfer.P005.m1780), (EN.Certificate.SharedKeys.v18334, EN.Certificate.DegreeTransfer.P005.m1822), (EN.Certificate.SharedKeys.v18369, EN.Certificate.DegreeTransfer.P005.m1781), (EN.Certificate.SharedKeys.v18782, EN.Certificate.DegreeTransfer.P005.m1808), (EN.Certificate.SharedKeys.v18824, EN.Certificate.DegreeTransfer.P005.m1782), (EN.Certificate.SharedKeys.v18334, EN.Certificate.DegreeTransfer.P005.m1830), (EN.Certificate.SharedKeys.v18369, EN.Certificate.DegreeTransfer.P005.m1783), (EN.Certificate.SharedKeys.v18782, EN.Certificate.DegreeTransfer.P005.m1809), (EN.Certificate.SharedKeys.v18824, EN.Certificate.DegreeTransfer.P005.m1784), (EN.Certificate.SharedKeys.v19292, EN.Certificate.DegreeTransfer.P005.m1823), (EN.Certificate.SharedKeys.v19334, EN.Certificate.DegreeTransfer.P005.m1785), (EN.Certificate.SharedKeys.v19843, EN.Certificate.DegreeTransfer.P005.m1810), (EN.Certificate.SharedKeys.v19894, EN.Certificate.DegreeTransfer.P005.m1786), (EN.Certificate.SharedKeys.v19921, EN.Certificate.DegreeTransfer.P005.m1831), (EN.Certificate.SharedKeys.v19938, EN.Certificate.DegreeTransfer.P005.m1795), (EN.Certificate.SharedKeys.v19975, EN.Certificate.DegreeTransfer.P005.m1815), (EN.Certificate.SharedKeys.v19996, EN.Certificate.DegreeTransfer.P005.m1796), (EN.Certificate.SharedKeys.v20312, EN.Certificate.DegreeTransfer.P005.m1826), (EN.Certificate.SharedKeys.v20360, EN.Certificate.DegreeTransfer.P005.m1797), (EN.Certificate.SharedKeys.v20596, EN.Certificate.DegreeTransfer.P005.m1816), (EN.Certificate.SharedKeys.v20654, EN.Certificate.DegreeTransfer.P005.m1798), (EN.Certificate.SharedKeys.v20312, EN.Certificate.DegreeTransfer.P005.m1832), (EN.Certificate.SharedKeys.v20360, EN.Certificate.DegreeTransfer.P005.m1799), (EN.Certificate.SharedKeys.v20596, EN.Certificate.DegreeTransfer.P005.m1817), (EN.Certificate.SharedKeys.v20654, EN.Certificate.DegreeTransfer.P005.m1800), (EN.Certificate.SharedKeys.v20719, EN.Certificate.DegreeTransfer.P005.m1827), (EN.Certificate.SharedKeys.v20756, EN.Certificate.DegreeTransfer.P005.m1801), (EN.Certificate.SharedKeys.v20778, EN.Certificate.DegreeTransfer.P005.m1818), (EN.Certificate.SharedKeys.v20805, EN.Certificate.DegreeTransfer.P005.m1802)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.DegreeTransfer.Extensions.x4_127_4 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (-123079) 67108864, #[(⟨6, 127, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 127, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2875, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6847, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6911, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7102, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7743, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7807, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7871, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7934, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7935, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8126, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 2), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00475 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (833895) 67108864, #[(⟨4, 30, 1, 1, #[0, 0, 1, 1]⟩, 1), (⟨4, 30, 1, 1, #[0, 0, 2, 1]⟩, -1), (⟨5, 62, 1, 1, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 1, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 0, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 1, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 2, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 254, 3, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 495, 5, 5, #[0, 0, 0, 1, 1]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00478, EN.Certificate.DegreeTransfer.P002.m0695), (EN.Certificate.SharedKeys.v01291, EN.Certificate.DegreeTransfer.P002.m0696), (EN.Certificate.SharedKeys.v02561, EN.Certificate.DegreeTransfer.P002.m0697), (EN.Certificate.SharedKeys.v02638, EN.Certificate.DegreeTransfer.P002.m0698), (EN.Certificate.SharedKeys.v03096, EN.Certificate.DegreeTransfer.P002.m0699), (EN.Certificate.SharedKeys.v01708, EN.Certificate.DegreeTransfer.P002.m0700), (EN.Certificate.SharedKeys.v03108, EN.Certificate.DegreeTransfer.P002.m0701), (EN.Certificate.SharedKeys.v03232, EN.Certificate.DegreeTransfer.P002.m0702), (EN.Certificate.SharedKeys.v03607, EN.Certificate.DegreeTransfer.P002.m0703)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 2), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00475 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (32973) 2097152, #[(⟨4, 30, 1, 1, #[0, 0, 1, 1]⟩, 1), (⟨4, 30, 1, 1, #[0, 0, 1, 2]⟩, -1), (⟨5, 62, 4, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 1, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 2, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 1, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 7, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 254, 3, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 254, 3, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 495, 5, 5, #[0, 0, 0, 1, 1]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00476, EN.Certificate.DegreeTransfer.P002.m0695), (EN.Certificate.SharedKeys.v01428, EN.Certificate.DegreeTransfer.P002.m0704), (EN.Certificate.SharedKeys.v02632, EN.Certificate.DegreeTransfer.P002.m0705), (EN.Certificate.SharedKeys.v02781, EN.Certificate.DegreeTransfer.P002.m0706), (EN.Certificate.SharedKeys.v03222, EN.Certificate.DegreeTransfer.P002.m0761), (EN.Certificate.SharedKeys.v01708, EN.Certificate.DegreeTransfer.P002.m0700), (EN.Certificate.SharedKeys.v03108, EN.Certificate.DegreeTransfer.P002.m0701), (EN.Certificate.SharedKeys.v03232, EN.Certificate.DegreeTransfer.P002.m0702), (EN.Certificate.SharedKeys.v03607, EN.Certificate.DegreeTransfer.P002.m0703)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 2), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00475 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1806567) 33554432, #[(⟨4, 30, 1, 1, #[0, 0, 1, 1]⟩, 1), (⟨4, 30, 1, 1, #[1, 0, 1, 1]⟩, -1), (⟨5, 62, 1, 1, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 221, 0, 0, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 221, 2, 2, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 1, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 254, 1, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 254, 3, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 495, 5, 5, #[0, 0, 0, 1, 1]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00487, EN.Certificate.DegreeTransfer.P002.m0695), (EN.Certificate.SharedKeys.v01280, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v01699, EN.Certificate.DegreeTransfer.P002.m0763), (EN.Certificate.SharedKeys.v02561, EN.Certificate.DegreeTransfer.P002.m0697), (EN.Certificate.SharedKeys.v03096, EN.Certificate.DegreeTransfer.P002.m0699), (EN.Certificate.SharedKeys.v02632, EN.Certificate.DegreeTransfer.P002.m0705), (EN.Certificate.SharedKeys.v03222, EN.Certificate.DegreeTransfer.P002.m0761), (EN.Certificate.SharedKeys.v03108, EN.Certificate.DegreeTransfer.P002.m0701), (EN.Certificate.SharedKeys.v03607, EN.Certificate.DegreeTransfer.P002.m0703)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 2), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00475 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-578915) 33554432, #[(⟨4, 30, 1, 1, #[0, 0, 1, 1]⟩, 1), (⟨4, 30, 1, 1, #[0, 1, 1, 1]⟩, -1), (⟨5, 62, 4, 4, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 221, 2, 2, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 7, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 254, 3, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 254, 1, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 254, 3, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 495, 5, 5, #[0, 0, 0, 1, 1]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00483, EN.Certificate.DegreeTransfer.P002.m0695), (EN.Certificate.SharedKeys.v01417, EN.Certificate.DegreeTransfer.P002.m0710), (EN.Certificate.SharedKeys.v01699, EN.Certificate.DegreeTransfer.P002.m0763), (EN.Certificate.SharedKeys.v02638, EN.Certificate.DegreeTransfer.P002.m0698), (EN.Certificate.SharedKeys.v03096, EN.Certificate.DegreeTransfer.P002.m0699), (EN.Certificate.SharedKeys.v02781, EN.Certificate.DegreeTransfer.P002.m0706), (EN.Certificate.SharedKeys.v03222, EN.Certificate.DegreeTransfer.P002.m0761), (EN.Certificate.SharedKeys.v03232, EN.Certificate.DegreeTransfer.P002.m0702), (EN.Certificate.SharedKeys.v03607, EN.Certificate.DegreeTransfer.P002.m0703)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01419 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1350227) 8388608, #[(⟨5, 62, 4, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 62, 4, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 246, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 254, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 10, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01423, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v04215, EN.Certificate.DegreeTransfer.P002.m0760), (EN.Certificate.SharedKeys.v04364, EN.Certificate.DegreeTransfer.P002.m0712), (EN.Certificate.SharedKeys.v06338, EN.Certificate.DegreeTransfer.P002.m0728), (EN.Certificate.SharedKeys.v06771, EN.Certificate.DegreeTransfer.P002.m0714), (EN.Certificate.SharedKeys.v06387, EN.Certificate.DegreeTransfer.P002.m0729), (EN.Certificate.SharedKeys.v06797, EN.Certificate.DegreeTransfer.P002.m0716), (EN.Certificate.SharedKeys.v09159, EN.Certificate.DegreeTransfer.P002.m0730), (EN.Certificate.SharedKeys.v09349, EN.Certificate.DegreeTransfer.P002.m0718), (EN.Certificate.SharedKeys.v07600, EN.Certificate.DegreeTransfer.P002.m0764), (EN.Certificate.SharedKeys.v07846, EN.Certificate.DegreeTransfer.P002.m0720), (EN.Certificate.SharedKeys.v10378, EN.Certificate.DegreeTransfer.P002.m0732), (EN.Certificate.SharedKeys.v10709, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v10404, EN.Certificate.DegreeTransfer.P002.m0748), (EN.Certificate.SharedKeys.v10723, EN.Certificate.DegreeTransfer.P002.m0724), (EN.Certificate.SharedKeys.v11247, EN.Certificate.DegreeTransfer.P002.m0734), (EN.Certificate.SharedKeys.v11472, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01419 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (459991) 16777216, #[(⟨5, 62, 4, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 62, 4, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 126, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 254, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 926, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 10, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 10, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01428, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v04120, EN.Certificate.DegreeTransfer.P002.m0711), (EN.Certificate.SharedKeys.v04364, EN.Certificate.DegreeTransfer.P002.m0712), (EN.Certificate.SharedKeys.v05648, EN.Certificate.DegreeTransfer.P002.m0713), (EN.Certificate.SharedKeys.v06771, EN.Certificate.DegreeTransfer.P002.m0714), (EN.Certificate.SharedKeys.v05683, EN.Certificate.DegreeTransfer.P002.m0715), (EN.Certificate.SharedKeys.v06797, EN.Certificate.DegreeTransfer.P002.m0716), (EN.Certificate.SharedKeys.v08467, EN.Certificate.DegreeTransfer.P002.m0717), (EN.Certificate.SharedKeys.v09349, EN.Certificate.DegreeTransfer.P002.m0718), (EN.Certificate.SharedKeys.v07279, EN.Certificate.DegreeTransfer.P002.m0719), (EN.Certificate.SharedKeys.v07846, EN.Certificate.DegreeTransfer.P002.m0720), (EN.Certificate.SharedKeys.v10034, EN.Certificate.DegreeTransfer.P002.m0721), (EN.Certificate.SharedKeys.v10709, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v10048, EN.Certificate.DegreeTransfer.P002.m0723), (EN.Certificate.SharedKeys.v10723, EN.Certificate.DegreeTransfer.P002.m0724), (EN.Certificate.SharedKeys.v11069, EN.Certificate.DegreeTransfer.P002.m0725), (EN.Certificate.SharedKeys.v11472, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01419 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (1302535) 33554432, #[(⟨5, 62, 4, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 62, 4, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 693, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1788, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1916, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2012, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01422, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v05015, EN.Certificate.DegreeTransfer.P002.m0751), (EN.Certificate.SharedKeys.v05648, EN.Certificate.DegreeTransfer.P002.m0713), (EN.Certificate.SharedKeys.v06338, EN.Certificate.DegreeTransfer.P002.m0728), (EN.Certificate.SharedKeys.v06771, EN.Certificate.DegreeTransfer.P002.m0714), (EN.Certificate.SharedKeys.v07440, EN.Certificate.DegreeTransfer.P002.m0736), (EN.Certificate.SharedKeys.v08467, EN.Certificate.DegreeTransfer.P002.m0717), (EN.Certificate.SharedKeys.v09159, EN.Certificate.DegreeTransfer.P002.m0730), (EN.Certificate.SharedKeys.v09349, EN.Certificate.DegreeTransfer.P002.m0718), (EN.Certificate.SharedKeys.v09760, EN.Certificate.DegreeTransfer.P002.m0737), (EN.Certificate.SharedKeys.v10034, EN.Certificate.DegreeTransfer.P002.m0721), (EN.Certificate.SharedKeys.v10378, EN.Certificate.DegreeTransfer.P002.m0732), (EN.Certificate.SharedKeys.v10709, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v10957, EN.Certificate.DegreeTransfer.P002.m0738), (EN.Certificate.SharedKeys.v11069, EN.Certificate.DegreeTransfer.P002.m0725), (EN.Certificate.SharedKeys.v11247, EN.Certificate.DegreeTransfer.P002.m0734), (EN.Certificate.SharedKeys.v11472, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01419 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-2451689) 33554432, #[(⟨5, 62, 4, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 62, 4, 4, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 693, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1788, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1884, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 10, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 10, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2012, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01421, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v05064, EN.Certificate.DegreeTransfer.P005.m1766), (EN.Certificate.SharedKeys.v05683, EN.Certificate.DegreeTransfer.P002.m0715), (EN.Certificate.SharedKeys.v06387, EN.Certificate.DegreeTransfer.P002.m0729), (EN.Certificate.SharedKeys.v06797, EN.Certificate.DegreeTransfer.P002.m0716), (EN.Certificate.SharedKeys.v07440, EN.Certificate.DegreeTransfer.P002.m0736), (EN.Certificate.SharedKeys.v08467, EN.Certificate.DegreeTransfer.P002.m0717), (EN.Certificate.SharedKeys.v09159, EN.Certificate.DegreeTransfer.P002.m0730), (EN.Certificate.SharedKeys.v09349, EN.Certificate.DegreeTransfer.P002.m0718), (EN.Certificate.SharedKeys.v09793, EN.Certificate.DegreeTransfer.P002.m0765), (EN.Certificate.SharedKeys.v10048, EN.Certificate.DegreeTransfer.P002.m0723), (EN.Certificate.SharedKeys.v10404, EN.Certificate.DegreeTransfer.P002.m0748), (EN.Certificate.SharedKeys.v10723, EN.Certificate.DegreeTransfer.P002.m0724), (EN.Certificate.SharedKeys.v10957, EN.Certificate.DegreeTransfer.P002.m0738), (EN.Certificate.SharedKeys.v11069, EN.Certificate.DegreeTransfer.P002.m0725), (EN.Certificate.SharedKeys.v11247, EN.Certificate.DegreeTransfer.P002.m0734), (EN.Certificate.SharedKeys.v11472, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01419 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1629909) 33554432, #[(⟨5, 62, 4, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 62, 4, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 922, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1916, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1884, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 10, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 10, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2012, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01420, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v07076, EN.Certificate.DegreeTransfer.P002.m0741), (EN.Certificate.SharedKeys.v07279, EN.Certificate.DegreeTransfer.P002.m0719), (EN.Certificate.SharedKeys.v07600, EN.Certificate.DegreeTransfer.P002.m0764), (EN.Certificate.SharedKeys.v07846, EN.Certificate.DegreeTransfer.P002.m0720), (EN.Certificate.SharedKeys.v09760, EN.Certificate.DegreeTransfer.P002.m0737), (EN.Certificate.SharedKeys.v10034, EN.Certificate.DegreeTransfer.P002.m0721), (EN.Certificate.SharedKeys.v10378, EN.Certificate.DegreeTransfer.P002.m0732), (EN.Certificate.SharedKeys.v10709, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v09793, EN.Certificate.DegreeTransfer.P002.m0765), (EN.Certificate.SharedKeys.v10048, EN.Certificate.DegreeTransfer.P002.m0723), (EN.Certificate.SharedKeys.v10404, EN.Certificate.DegreeTransfer.P002.m0748), (EN.Certificate.SharedKeys.v10723, EN.Certificate.DegreeTransfer.P002.m0724), (EN.Certificate.SharedKeys.v10957, EN.Certificate.DegreeTransfer.P002.m0738), (EN.Certificate.SharedKeys.v11069, EN.Certificate.DegreeTransfer.P002.m0725), (EN.Certificate.SharedKeys.v11247, EN.Certificate.DegreeTransfer.P002.m0734), (EN.Certificate.SharedKeys.v11472, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01282 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1473259) 67108864, #[(⟨5, 62, 1, 1, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 62, 1, 1, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 126, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 254, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 926, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01291, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v04072, EN.Certificate.DegreeTransfer.P002.m0711), (EN.Certificate.SharedKeys.v04322, EN.Certificate.DegreeTransfer.P002.m0712), (EN.Certificate.SharedKeys.v05494, EN.Certificate.DegreeTransfer.P002.m0713), (EN.Certificate.SharedKeys.v06660, EN.Certificate.DegreeTransfer.P002.m0714), (EN.Certificate.SharedKeys.v05543, EN.Certificate.DegreeTransfer.P002.m0715), (EN.Certificate.SharedKeys.v06714, EN.Certificate.DegreeTransfer.P002.m0716), (EN.Certificate.SharedKeys.v08339, EN.Certificate.DegreeTransfer.P002.m0717), (EN.Certificate.SharedKeys.v09221, EN.Certificate.DegreeTransfer.P002.m0718), (EN.Certificate.SharedKeys.v07250, EN.Certificate.DegreeTransfer.P002.m0719), (EN.Certificate.SharedKeys.v07786, EN.Certificate.DegreeTransfer.P002.m0720), (EN.Certificate.SharedKeys.v09859, EN.Certificate.DegreeTransfer.P002.m0721), (EN.Certificate.SharedKeys.v10478, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v09908, EN.Certificate.DegreeTransfer.P002.m0723), (EN.Certificate.SharedKeys.v10534, EN.Certificate.DegreeTransfer.P002.m0724), (EN.Certificate.SharedKeys.v10999, EN.Certificate.DegreeTransfer.P002.m0725), (EN.Certificate.SharedKeys.v11425, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01282 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-97427) 33554432, #[(⟨5, 62, 1, 1, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 62, 1, 1, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 246, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 254, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01286, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v04214, EN.Certificate.DegreeTransfer.P002.m0727), (EN.Certificate.SharedKeys.v04322, EN.Certificate.DegreeTransfer.P002.m0712), (EN.Certificate.SharedKeys.v06212, EN.Certificate.DegreeTransfer.P002.m0728), (EN.Certificate.SharedKeys.v06660, EN.Certificate.DegreeTransfer.P002.m0714), (EN.Certificate.SharedKeys.v06261, EN.Certificate.DegreeTransfer.P002.m0729), (EN.Certificate.SharedKeys.v06714, EN.Certificate.DegreeTransfer.P002.m0716), (EN.Certificate.SharedKeys.v09092, EN.Certificate.DegreeTransfer.P005.m1853), (EN.Certificate.SharedKeys.v09221, EN.Certificate.DegreeTransfer.P002.m0718), (EN.Certificate.SharedKeys.v07599, EN.Certificate.DegreeTransfer.P002.m0731), (EN.Certificate.SharedKeys.v07786, EN.Certificate.DegreeTransfer.P002.m0720), (EN.Certificate.SharedKeys.v10279, EN.Certificate.DegreeTransfer.P002.m0744), (EN.Certificate.SharedKeys.v10478, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v10311, EN.Certificate.DegreeTransfer.P002.m0733), (EN.Certificate.SharedKeys.v10534, EN.Certificate.DegreeTransfer.P002.m0724), (EN.Certificate.SharedKeys.v11200, EN.Certificate.DegreeTransfer.P002.m0734), (EN.Certificate.SharedKeys.v11425, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01282 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (3553717) 67108864, #[(⟨5, 62, 1, 1, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 62, 1, 1, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 693, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1751, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1788, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1884, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2013, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01285, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v04992, EN.Certificate.DegreeTransfer.P002.m0751), (EN.Certificate.SharedKeys.v05494, EN.Certificate.DegreeTransfer.P002.m0713), (EN.Certificate.SharedKeys.v06212, EN.Certificate.DegreeTransfer.P002.m0728), (EN.Certificate.SharedKeys.v06660, EN.Certificate.DegreeTransfer.P002.m0714), (EN.Certificate.SharedKeys.v07408, EN.Certificate.DegreeTransfer.P005.m1854), (EN.Certificate.SharedKeys.v08339, EN.Certificate.DegreeTransfer.P002.m0717), (EN.Certificate.SharedKeys.v09092, EN.Certificate.DegreeTransfer.P005.m1853), (EN.Certificate.SharedKeys.v09221, EN.Certificate.DegreeTransfer.P002.m0718), (EN.Certificate.SharedKeys.v09745, EN.Certificate.DegreeTransfer.P002.m0758), (EN.Certificate.SharedKeys.v09859, EN.Certificate.DegreeTransfer.P002.m0721), (EN.Certificate.SharedKeys.v10279, EN.Certificate.DegreeTransfer.P002.m0744), (EN.Certificate.SharedKeys.v10478, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v10930, EN.Certificate.DegreeTransfer.P002.m0738), (EN.Certificate.SharedKeys.v10999, EN.Certificate.DegreeTransfer.P002.m0725), (EN.Certificate.SharedKeys.v11200, EN.Certificate.DegreeTransfer.P002.m0734), (EN.Certificate.SharedKeys.v11425, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01282 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-224837) 33554432, #[(⟨5, 62, 1, 1, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 62, 1, 1, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 693, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1751, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1788, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2013, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01284, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v05016, EN.Certificate.DegreeTransfer.P002.m0739), (EN.Certificate.SharedKeys.v05543, EN.Certificate.DegreeTransfer.P002.m0715), (EN.Certificate.SharedKeys.v06261, EN.Certificate.DegreeTransfer.P002.m0729), (EN.Certificate.SharedKeys.v06714, EN.Certificate.DegreeTransfer.P002.m0716), (EN.Certificate.SharedKeys.v07408, EN.Certificate.DegreeTransfer.P005.m1854), (EN.Certificate.SharedKeys.v08339, EN.Certificate.DegreeTransfer.P002.m0717), (EN.Certificate.SharedKeys.v09092, EN.Certificate.DegreeTransfer.P005.m1853), (EN.Certificate.SharedKeys.v09221, EN.Certificate.DegreeTransfer.P002.m0718), (EN.Certificate.SharedKeys.v09762, EN.Certificate.DegreeTransfer.P002.m0740), (EN.Certificate.SharedKeys.v09908, EN.Certificate.DegreeTransfer.P002.m0723), (EN.Certificate.SharedKeys.v10311, EN.Certificate.DegreeTransfer.P002.m0733), (EN.Certificate.SharedKeys.v10534, EN.Certificate.DegreeTransfer.P002.m0724), (EN.Certificate.SharedKeys.v10930, EN.Certificate.DegreeTransfer.P002.m0738), (EN.Certificate.SharedKeys.v10999, EN.Certificate.DegreeTransfer.P002.m0725), (EN.Certificate.SharedKeys.v11200, EN.Certificate.DegreeTransfer.P002.m0734), (EN.Certificate.SharedKeys.v11425, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01282 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (84081) 67108864, #[(⟨5, 62, 1, 1, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 62, 1, 1, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 922, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2013, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01283, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v07042, EN.Certificate.DegreeTransfer.P002.m0741), (EN.Certificate.SharedKeys.v07250, EN.Certificate.DegreeTransfer.P002.m0719), (EN.Certificate.SharedKeys.v07599, EN.Certificate.DegreeTransfer.P002.m0731), (EN.Certificate.SharedKeys.v07786, EN.Certificate.DegreeTransfer.P002.m0720), (EN.Certificate.SharedKeys.v09745, EN.Certificate.DegreeTransfer.P002.m0758), (EN.Certificate.SharedKeys.v09859, EN.Certificate.DegreeTransfer.P002.m0721), (EN.Certificate.SharedKeys.v10279, EN.Certificate.DegreeTransfer.P002.m0744), (EN.Certificate.SharedKeys.v10478, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v09762, EN.Certificate.DegreeTransfer.P002.m0740), (EN.Certificate.SharedKeys.v09908, EN.Certificate.DegreeTransfer.P002.m0723), (EN.Certificate.SharedKeys.v10311, EN.Certificate.DegreeTransfer.P002.m0733), (EN.Certificate.SharedKeys.v10534, EN.Certificate.DegreeTransfer.P002.m0724), (EN.Certificate.SharedKeys.v10930, EN.Certificate.DegreeTransfer.P002.m0738), (EN.Certificate.SharedKeys.v10999, EN.Certificate.DegreeTransfer.P002.m0725), (EN.Certificate.SharedKeys.v11200, EN.Certificate.DegreeTransfer.P002.m0734), (EN.Certificate.SharedKeys.v11425, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 4 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

noncomputable def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15]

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

end EN.Certificate.ReplayDegreeRows.Rows02784
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02800

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04209 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1293813) 33554432, #[(⟨6, 246, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 246, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 502, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1006, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3054, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3054, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7150, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3064, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04215, EN.Certificate.DegreeTransfer.P005.m1855), (EN.Certificate.SharedKeys.v16032, EN.Certificate.DegreeTransfer.P005.m1856), (EN.Certificate.SharedKeys.v16089, EN.Certificate.DegreeTransfer.P005.m1857), (EN.Certificate.SharedKeys.v16933, EN.Certificate.DegreeTransfer.P005.m1858), (EN.Certificate.SharedKeys.v17236, EN.Certificate.DegreeTransfer.P005.m1859), (EN.Certificate.SharedKeys.v16948, EN.Certificate.DegreeTransfer.P005.m1860), (EN.Certificate.SharedKeys.v17245, EN.Certificate.DegreeTransfer.P005.m1861), (EN.Certificate.SharedKeys.v18865, EN.Certificate.DegreeTransfer.P005.m1862), (EN.Certificate.SharedKeys.v19342, EN.Certificate.DegreeTransfer.P005.m1863), (EN.Certificate.SharedKeys.v17117, EN.Certificate.DegreeTransfer.P005.m1864), (EN.Certificate.SharedKeys.v17328, EN.Certificate.DegreeTransfer.P005.m1865), (EN.Certificate.SharedKeys.v19107, EN.Certificate.DegreeTransfer.P005.m1866), (EN.Certificate.SharedKeys.v19615, EN.Certificate.DegreeTransfer.P005.m1867), (EN.Certificate.SharedKeys.v19115, EN.Certificate.DegreeTransfer.P005.m1868), (EN.Certificate.SharedKeys.v19624, EN.Certificate.DegreeTransfer.P005.m1869), (EN.Certificate.SharedKeys.v20830, EN.Certificate.DegreeTransfer.P005.m1870), (EN.Certificate.SharedKeys.v20961, EN.Certificate.DegreeTransfer.P005.m1871), (EN.Certificate.SharedKeys.v17292, EN.Certificate.DegreeTransfer.P005.m1872), (EN.Certificate.SharedKeys.v17348, EN.Certificate.DegreeTransfer.P005.m1873), (EN.Certificate.SharedKeys.v19535, EN.Certificate.DegreeTransfer.P005.m1874), (EN.Certificate.SharedKeys.v19645, EN.Certificate.DegreeTransfer.P005.m1875), (EN.Certificate.SharedKeys.v19544, EN.Certificate.DegreeTransfer.P005.m1876), (EN.Certificate.SharedKeys.v19654, EN.Certificate.DegreeTransfer.P005.m1877), (EN.Certificate.SharedKeys.v20945, EN.Certificate.DegreeTransfer.P005.m1878), (EN.Certificate.SharedKeys.v20991, EN.Certificate.DegreeTransfer.P005.m1879), (EN.Certificate.SharedKeys.v20148, EN.Certificate.DegreeTransfer.P005.m1880), (EN.Certificate.SharedKeys.v20428, EN.Certificate.DegreeTransfer.P005.m1881), (EN.Certificate.SharedKeys.v21106, EN.Certificate.DegreeTransfer.P005.m1882), (EN.Certificate.SharedKeys.v21155, EN.Certificate.DegreeTransfer.P005.m1883), (EN.Certificate.SharedKeys.v21115, EN.Certificate.DegreeTransfer.P005.m1884), (EN.Certificate.SharedKeys.v21161, EN.Certificate.DegreeTransfer.P005.m1885), (EN.Certificate.SharedKeys.v21216, EN.Certificate.DegreeTransfer.P005.m1886), (EN.Certificate.SharedKeys.v21250, EN.Certificate.DegreeTransfer.P005.m1887)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.DegreeTransfer.Extensions.x4_246_0 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04209 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-2992595) 67108864, #[(⟨6, 246, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 246, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 502, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1006, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3054, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3054, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7150, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3064, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04214, EN.Certificate.DegreeTransfer.P005.m1855), (EN.Certificate.SharedKeys.v16042, EN.Certificate.DegreeTransfer.P005.m1888), (EN.Certificate.SharedKeys.v16089, EN.Certificate.DegreeTransfer.P005.m1857), (EN.Certificate.SharedKeys.v16959, EN.Certificate.DegreeTransfer.P005.m1889), (EN.Certificate.SharedKeys.v17236, EN.Certificate.DegreeTransfer.P005.m1859), (EN.Certificate.SharedKeys.v16963, EN.Certificate.DegreeTransfer.P005.m1890), (EN.Certificate.SharedKeys.v17245, EN.Certificate.DegreeTransfer.P005.m1861), (EN.Certificate.SharedKeys.v18877, EN.Certificate.DegreeTransfer.P005.m1891), (EN.Certificate.SharedKeys.v19342, EN.Certificate.DegreeTransfer.P005.m1863), (EN.Certificate.SharedKeys.v17277, EN.Certificate.DegreeTransfer.P005.m1892), (EN.Certificate.SharedKeys.v17328, EN.Certificate.DegreeTransfer.P005.m1865), (EN.Certificate.SharedKeys.v19505, EN.Certificate.DegreeTransfer.P005.m1893), (EN.Certificate.SharedKeys.v19615, EN.Certificate.DegreeTransfer.P005.m1867), (EN.Certificate.SharedKeys.v19514, EN.Certificate.DegreeTransfer.P005.m1894), (EN.Certificate.SharedKeys.v19624, EN.Certificate.DegreeTransfer.P005.m1869), (EN.Certificate.SharedKeys.v20931, EN.Certificate.DegreeTransfer.P005.m1895), (EN.Certificate.SharedKeys.v20961, EN.Certificate.DegreeTransfer.P005.m1871), (EN.Certificate.SharedKeys.v17131, EN.Certificate.DegreeTransfer.P005.m1896), (EN.Certificate.SharedKeys.v17348, EN.Certificate.DegreeTransfer.P005.m1873), (EN.Certificate.SharedKeys.v19128, EN.Certificate.DegreeTransfer.P005.m1897), (EN.Certificate.SharedKeys.v19645, EN.Certificate.DegreeTransfer.P005.m1875), (EN.Certificate.SharedKeys.v19137, EN.Certificate.DegreeTransfer.P005.m1898), (EN.Certificate.SharedKeys.v19654, EN.Certificate.DegreeTransfer.P005.m1877), (EN.Certificate.SharedKeys.v20853, EN.Certificate.DegreeTransfer.P005.m1899), (EN.Certificate.SharedKeys.v20991, EN.Certificate.DegreeTransfer.P005.m1879), (EN.Certificate.SharedKeys.v20159, EN.Certificate.DegreeTransfer.P005.m1900), (EN.Certificate.SharedKeys.v20428, EN.Certificate.DegreeTransfer.P005.m1881), (EN.Certificate.SharedKeys.v21127, EN.Certificate.DegreeTransfer.P005.m1901), (EN.Certificate.SharedKeys.v21155, EN.Certificate.DegreeTransfer.P005.m1883), (EN.Certificate.SharedKeys.v21129, EN.Certificate.DegreeTransfer.P005.m1902), (EN.Certificate.SharedKeys.v21161, EN.Certificate.DegreeTransfer.P005.m1885), (EN.Certificate.SharedKeys.v21225, EN.Certificate.DegreeTransfer.P005.m1903), (EN.Certificate.SharedKeys.v21250, EN.Certificate.DegreeTransfer.P005.m1887)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.DegreeTransfer.Extensions.x4_246_1 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04209 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-8136031) 67108864, #[(⟨6, 246, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 246, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2922, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3054, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7084, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7150, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15796, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04213, EN.Certificate.DegreeTransfer.P005.m1855), (EN.Certificate.SharedKeys.v16859, EN.Certificate.DegreeTransfer.P005.m1904), (EN.Certificate.SharedKeys.v16933, EN.Certificate.DegreeTransfer.P005.m1858), (EN.Certificate.SharedKeys.v16959, EN.Certificate.DegreeTransfer.P005.m1889), (EN.Certificate.SharedKeys.v17236, EN.Certificate.DegreeTransfer.P005.m1859), (EN.Certificate.SharedKeys.v18829, EN.Certificate.DegreeTransfer.P005.m1905), (EN.Certificate.SharedKeys.v18865, EN.Certificate.DegreeTransfer.P005.m1862), (EN.Certificate.SharedKeys.v18877, EN.Certificate.DegreeTransfer.P005.m1891), (EN.Certificate.SharedKeys.v19342, EN.Certificate.DegreeTransfer.P005.m1863), (EN.Certificate.SharedKeys.v19017, EN.Certificate.DegreeTransfer.P005.m1906), (EN.Certificate.SharedKeys.v19107, EN.Certificate.DegreeTransfer.P005.m1866), (EN.Certificate.SharedKeys.v19505, EN.Certificate.DegreeTransfer.P005.m1893), (EN.Certificate.SharedKeys.v19615, EN.Certificate.DegreeTransfer.P005.m1867), (EN.Certificate.SharedKeys.v20806, EN.Certificate.DegreeTransfer.P005.m1907), (EN.Certificate.SharedKeys.v20830, EN.Certificate.DegreeTransfer.P005.m1870), (EN.Certificate.SharedKeys.v20931, EN.Certificate.DegreeTransfer.P005.m1895), (EN.Certificate.SharedKeys.v20961, EN.Certificate.DegreeTransfer.P005.m1871), (EN.Certificate.SharedKeys.v19038, EN.Certificate.DegreeTransfer.P005.m1908), (EN.Certificate.SharedKeys.v19535, EN.Certificate.DegreeTransfer.P005.m1874), (EN.Certificate.SharedKeys.v19128, EN.Certificate.DegreeTransfer.P005.m1897), (EN.Certificate.SharedKeys.v19645, EN.Certificate.DegreeTransfer.P005.m1875), (EN.Certificate.SharedKeys.v20815, EN.Certificate.DegreeTransfer.P005.m1909), (EN.Certificate.SharedKeys.v20945, EN.Certificate.DegreeTransfer.P005.m1878), (EN.Certificate.SharedKeys.v20853, EN.Certificate.DegreeTransfer.P005.m1899), (EN.Certificate.SharedKeys.v20991, EN.Certificate.DegreeTransfer.P005.m1879), (EN.Certificate.SharedKeys.v21090, EN.Certificate.DegreeTransfer.P005.m1910), (EN.Certificate.SharedKeys.v21106, EN.Certificate.DegreeTransfer.P005.m1882), (EN.Certificate.SharedKeys.v21127, EN.Certificate.DegreeTransfer.P005.m1901), (EN.Certificate.SharedKeys.v21155, EN.Certificate.DegreeTransfer.P005.m1883), (EN.Certificate.SharedKeys.v21179, EN.Certificate.DegreeTransfer.P005.m1911), (EN.Certificate.SharedKeys.v21216, EN.Certificate.DegreeTransfer.P005.m1886), (EN.Certificate.SharedKeys.v21225, EN.Certificate.DegreeTransfer.P005.m1903), (EN.Certificate.SharedKeys.v21250, EN.Certificate.DegreeTransfer.P005.m1887)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.DegreeTransfer.Extensions.x4_246_2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04209 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (4387379) 67108864, #[(⟨6, 246, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 246, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2922, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3054, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7084, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7150, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15796, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04212, EN.Certificate.DegreeTransfer.P005.m1855), (EN.Certificate.SharedKeys.v16866, EN.Certificate.DegreeTransfer.P005.m1912), (EN.Certificate.SharedKeys.v16948, EN.Certificate.DegreeTransfer.P005.m1860), (EN.Certificate.SharedKeys.v16963, EN.Certificate.DegreeTransfer.P005.m1890), (EN.Certificate.SharedKeys.v17245, EN.Certificate.DegreeTransfer.P005.m1861), (EN.Certificate.SharedKeys.v18829, EN.Certificate.DegreeTransfer.P005.m1905), (EN.Certificate.SharedKeys.v18865, EN.Certificate.DegreeTransfer.P005.m1862), (EN.Certificate.SharedKeys.v18877, EN.Certificate.DegreeTransfer.P005.m1891), (EN.Certificate.SharedKeys.v19342, EN.Certificate.DegreeTransfer.P005.m1863), (EN.Certificate.SharedKeys.v19025, EN.Certificate.DegreeTransfer.P005.m1913), (EN.Certificate.SharedKeys.v19115, EN.Certificate.DegreeTransfer.P005.m1868), (EN.Certificate.SharedKeys.v19514, EN.Certificate.DegreeTransfer.P005.m1894), (EN.Certificate.SharedKeys.v19624, EN.Certificate.DegreeTransfer.P005.m1869), (EN.Certificate.SharedKeys.v20806, EN.Certificate.DegreeTransfer.P005.m1907), (EN.Certificate.SharedKeys.v20830, EN.Certificate.DegreeTransfer.P005.m1870), (EN.Certificate.SharedKeys.v20931, EN.Certificate.DegreeTransfer.P005.m1895), (EN.Certificate.SharedKeys.v20961, EN.Certificate.DegreeTransfer.P005.m1871), (EN.Certificate.SharedKeys.v19047, EN.Certificate.DegreeTransfer.P005.m1914), (EN.Certificate.SharedKeys.v19544, EN.Certificate.DegreeTransfer.P005.m1876), (EN.Certificate.SharedKeys.v19137, EN.Certificate.DegreeTransfer.P005.m1898), (EN.Certificate.SharedKeys.v19654, EN.Certificate.DegreeTransfer.P005.m1877), (EN.Certificate.SharedKeys.v20815, EN.Certificate.DegreeTransfer.P005.m1909), (EN.Certificate.SharedKeys.v20945, EN.Certificate.DegreeTransfer.P005.m1878), (EN.Certificate.SharedKeys.v20853, EN.Certificate.DegreeTransfer.P005.m1899), (EN.Certificate.SharedKeys.v20991, EN.Certificate.DegreeTransfer.P005.m1879), (EN.Certificate.SharedKeys.v21095, EN.Certificate.DegreeTransfer.P005.m1915), (EN.Certificate.SharedKeys.v21115, EN.Certificate.DegreeTransfer.P005.m1884), (EN.Certificate.SharedKeys.v21129, EN.Certificate.DegreeTransfer.P005.m1902), (EN.Certificate.SharedKeys.v21161, EN.Certificate.DegreeTransfer.P005.m1885), (EN.Certificate.SharedKeys.v21179, EN.Certificate.DegreeTransfer.P005.m1911), (EN.Certificate.SharedKeys.v21216, EN.Certificate.DegreeTransfer.P005.m1886), (EN.Certificate.SharedKeys.v21225, EN.Certificate.DegreeTransfer.P005.m1903), (EN.Certificate.SharedKeys.v21250, EN.Certificate.DegreeTransfer.P005.m1887)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.DegreeTransfer.Extensions.x4_246_3 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04209 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (2522513) 67108864, #[(⟨6, 246, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 246, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2936, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3064, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15796, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15796, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04211, EN.Certificate.DegreeTransfer.P005.m1855), (EN.Certificate.SharedKeys.v17014, EN.Certificate.DegreeTransfer.P005.m1916), (EN.Certificate.SharedKeys.v17117, EN.Certificate.DegreeTransfer.P005.m1864), (EN.Certificate.SharedKeys.v17277, EN.Certificate.DegreeTransfer.P005.m1892), (EN.Certificate.SharedKeys.v17328, EN.Certificate.DegreeTransfer.P005.m1865), (EN.Certificate.SharedKeys.v19017, EN.Certificate.DegreeTransfer.P005.m1906), (EN.Certificate.SharedKeys.v19107, EN.Certificate.DegreeTransfer.P005.m1866), (EN.Certificate.SharedKeys.v19505, EN.Certificate.DegreeTransfer.P005.m1893), (EN.Certificate.SharedKeys.v19615, EN.Certificate.DegreeTransfer.P005.m1867), (EN.Certificate.SharedKeys.v19025, EN.Certificate.DegreeTransfer.P005.m1913), (EN.Certificate.SharedKeys.v19115, EN.Certificate.DegreeTransfer.P005.m1868), (EN.Certificate.SharedKeys.v19514, EN.Certificate.DegreeTransfer.P005.m1894), (EN.Certificate.SharedKeys.v19624, EN.Certificate.DegreeTransfer.P005.m1869), (EN.Certificate.SharedKeys.v20806, EN.Certificate.DegreeTransfer.P005.m1907), (EN.Certificate.SharedKeys.v20830, EN.Certificate.DegreeTransfer.P005.m1870), (EN.Certificate.SharedKeys.v20931, EN.Certificate.DegreeTransfer.P005.m1895), (EN.Certificate.SharedKeys.v20961, EN.Certificate.DegreeTransfer.P005.m1871), (EN.Certificate.SharedKeys.v20109, EN.Certificate.DegreeTransfer.P005.m1917), (EN.Certificate.SharedKeys.v20148, EN.Certificate.DegreeTransfer.P005.m1880), (EN.Certificate.SharedKeys.v20159, EN.Certificate.DegreeTransfer.P005.m1900), (EN.Certificate.SharedKeys.v20428, EN.Certificate.DegreeTransfer.P005.m1881), (EN.Certificate.SharedKeys.v21090, EN.Certificate.DegreeTransfer.P005.m1910), (EN.Certificate.SharedKeys.v21106, EN.Certificate.DegreeTransfer.P005.m1882), (EN.Certificate.SharedKeys.v21127, EN.Certificate.DegreeTransfer.P005.m1901), (EN.Certificate.SharedKeys.v21155, EN.Certificate.DegreeTransfer.P005.m1883), (EN.Certificate.SharedKeys.v21095, EN.Certificate.DegreeTransfer.P005.m1915), (EN.Certificate.SharedKeys.v21115, EN.Certificate.DegreeTransfer.P005.m1884), (EN.Certificate.SharedKeys.v21129, EN.Certificate.DegreeTransfer.P005.m1902), (EN.Certificate.SharedKeys.v21161, EN.Certificate.DegreeTransfer.P005.m1885), (EN.Certificate.SharedKeys.v21179, EN.Certificate.DegreeTransfer.P005.m1911), (EN.Certificate.SharedKeys.v21216, EN.Certificate.DegreeTransfer.P005.m1886), (EN.Certificate.SharedKeys.v21225, EN.Certificate.DegreeTransfer.P005.m1903), (EN.Certificate.SharedKeys.v21250, EN.Certificate.DegreeTransfer.P005.m1887)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.DegreeTransfer.Extensions.x4_246_4 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04209 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (2748395) 67108864, #[(⟨6, 246, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 246, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2936, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3064, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15796, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15796, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04210, EN.Certificate.DegreeTransfer.P005.m1855), (EN.Certificate.SharedKeys.v17028, EN.Certificate.DegreeTransfer.P005.m1918), (EN.Certificate.SharedKeys.v17292, EN.Certificate.DegreeTransfer.P005.m1872), (EN.Certificate.SharedKeys.v17131, EN.Certificate.DegreeTransfer.P005.m1896), (EN.Certificate.SharedKeys.v17348, EN.Certificate.DegreeTransfer.P005.m1873), (EN.Certificate.SharedKeys.v19038, EN.Certificate.DegreeTransfer.P005.m1908), (EN.Certificate.SharedKeys.v19535, EN.Certificate.DegreeTransfer.P005.m1874), (EN.Certificate.SharedKeys.v19128, EN.Certificate.DegreeTransfer.P005.m1897), (EN.Certificate.SharedKeys.v19645, EN.Certificate.DegreeTransfer.P005.m1875), (EN.Certificate.SharedKeys.v19047, EN.Certificate.DegreeTransfer.P005.m1914), (EN.Certificate.SharedKeys.v19544, EN.Certificate.DegreeTransfer.P005.m1876), (EN.Certificate.SharedKeys.v19137, EN.Certificate.DegreeTransfer.P005.m1898), (EN.Certificate.SharedKeys.v19654, EN.Certificate.DegreeTransfer.P005.m1877), (EN.Certificate.SharedKeys.v20815, EN.Certificate.DegreeTransfer.P005.m1909), (EN.Certificate.SharedKeys.v20945, EN.Certificate.DegreeTransfer.P005.m1878), (EN.Certificate.SharedKeys.v20853, EN.Certificate.DegreeTransfer.P005.m1899), (EN.Certificate.SharedKeys.v20991, EN.Certificate.DegreeTransfer.P005.m1879), (EN.Certificate.SharedKeys.v20109, EN.Certificate.DegreeTransfer.P005.m1917), (EN.Certificate.SharedKeys.v20148, EN.Certificate.DegreeTransfer.P005.m1880), (EN.Certificate.SharedKeys.v20159, EN.Certificate.DegreeTransfer.P005.m1900), (EN.Certificate.SharedKeys.v20428, EN.Certificate.DegreeTransfer.P005.m1881), (EN.Certificate.SharedKeys.v21090, EN.Certificate.DegreeTransfer.P005.m1910), (EN.Certificate.SharedKeys.v21106, EN.Certificate.DegreeTransfer.P005.m1882), (EN.Certificate.SharedKeys.v21127, EN.Certificate.DegreeTransfer.P005.m1901), (EN.Certificate.SharedKeys.v21155, EN.Certificate.DegreeTransfer.P005.m1883), (EN.Certificate.SharedKeys.v21095, EN.Certificate.DegreeTransfer.P005.m1915), (EN.Certificate.SharedKeys.v21115, EN.Certificate.DegreeTransfer.P005.m1884), (EN.Certificate.SharedKeys.v21129, EN.Certificate.DegreeTransfer.P005.m1902), (EN.Certificate.SharedKeys.v21161, EN.Certificate.DegreeTransfer.P005.m1885), (EN.Certificate.SharedKeys.v21179, EN.Certificate.DegreeTransfer.P005.m1911), (EN.Certificate.SharedKeys.v21216, EN.Certificate.DegreeTransfer.P005.m1886), (EN.Certificate.SharedKeys.v21225, EN.Certificate.DegreeTransfer.P005.m1903), (EN.Certificate.SharedKeys.v21250, EN.Certificate.DegreeTransfer.P005.m1887)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.DegreeTransfer.Extensions.x4_246_5 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00506 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1715559) 33554432, #[(⟨4, 30, 1, 2, #[1, 1, 0, 0]⟩, 1), (⟨4, 30, 1, 2, #[2, 1, 0, 0]⟩, -1), (⟨5, 62, 1, 2, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 2, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 2, #[1, 0, 1, 0, 0]⟩, -2), (⟨5, 254, 1, 3, #[1, 1, 0, 0, 0]⟩, -2), (⟨5, 254, 1, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 495, 5, 6, #[0, 1, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00511, EN.Certificate.DegreeTransfer.P002.m0695), (EN.Certificate.SharedKeys.v01307, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v01724, EN.Certificate.DegreeTransfer.P002.m0709), (EN.Certificate.SharedKeys.v02583, EN.Certificate.DegreeTransfer.P002.m0697), (EN.Certificate.SharedKeys.v03145, EN.Certificate.DegreeTransfer.P002.m0699), (EN.Certificate.SharedKeys.v02583, EN.Certificate.DegreeTransfer.P002.m0705), (EN.Certificate.SharedKeys.v03145, EN.Certificate.DegreeTransfer.P002.m0707), (EN.Certificate.SharedKeys.v03154, EN.Certificate.DegreeTransfer.P002.m0701), (EN.Certificate.SharedKeys.v03625, EN.Certificate.DegreeTransfer.P002.m0703)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00506 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (73601) 2097152, #[(⟨4, 30, 1, 2, #[1, 1, 0, 0]⟩, 1), (⟨4, 30, 1, 2, #[1, 2, 0, 0]⟩, -1), (⟨5, 62, 4, 5, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 2, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 7, #[0, 1, 0, 1, 0]⟩, -2), (⟨5, 254, 1, 3, #[1, 1, 0, 0, 0]⟩, -2), (⟨5, 254, 3, 6, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 495, 5, 6, #[0, 1, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00508, EN.Certificate.DegreeTransfer.P002.m0695), (EN.Certificate.SharedKeys.v01444, EN.Certificate.DegreeTransfer.P002.m0710), (EN.Certificate.SharedKeys.v01724, EN.Certificate.DegreeTransfer.P002.m0709), (EN.Certificate.SharedKeys.v02708, EN.Certificate.DegreeTransfer.P002.m0698), (EN.Certificate.SharedKeys.v03145, EN.Certificate.DegreeTransfer.P002.m0699), (EN.Certificate.SharedKeys.v02708, EN.Certificate.DegreeTransfer.P002.m0742), (EN.Certificate.SharedKeys.v03145, EN.Certificate.DegreeTransfer.P002.m0707), (EN.Certificate.SharedKeys.v03238, EN.Certificate.DegreeTransfer.P002.m0766), (EN.Certificate.SharedKeys.v03625, EN.Certificate.DegreeTransfer.P002.m0703)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00506 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1672815) 67108864, #[(⟨4, 30, 1, 2, #[1, 1, 0, 0]⟩, 1), (⟨4, 30, 1, 2, #[1, 1, 0, 1]⟩, -1), (⟨5, 62, 1, 4, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 221, 0, 2, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 2, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 254, 1, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 254, 3, 6, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 495, 5, 6, #[0, 1, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00507, EN.Certificate.DegreeTransfer.P002.m0743), (EN.Certificate.SharedKeys.v01338, EN.Certificate.DegreeTransfer.P002.m0696), (EN.Certificate.SharedKeys.v02583, EN.Certificate.DegreeTransfer.P002.m0697), (EN.Certificate.SharedKeys.v02708, EN.Certificate.DegreeTransfer.P002.m0698), (EN.Certificate.SharedKeys.v03145, EN.Certificate.DegreeTransfer.P002.m0699), (EN.Certificate.SharedKeys.v01731, EN.Certificate.DegreeTransfer.P002.m0767), (EN.Certificate.SharedKeys.v03154, EN.Certificate.DegreeTransfer.P002.m0701), (EN.Certificate.SharedKeys.v03238, EN.Certificate.DegreeTransfer.P002.m0766), (EN.Certificate.SharedKeys.v03625, EN.Certificate.DegreeTransfer.P002.m0703)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (-1672815) 67108864, #[(⟨4, 30, 1, 2, #[1, 1, 0, 0]⟩, 1), (⟨4, 30, 1, 2, #[1, 1, 0, 1]⟩, -1), (⟨5, 62, 1, 4, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 221, 0, 2, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 2, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 254, 1, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 254, 3, 6, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 495, 5, 6, #[0, 1, 1, 0, 0]⟩, -1)]⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01437 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-4817149) 33554432, #[(⟨5, 62, 4, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 62, 4, 5, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 246, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 254, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 766, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1788, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1917, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 2014, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01440, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v04221, EN.Certificate.DegreeTransfer.P002.m0760), (EN.Certificate.SharedKeys.v04370, EN.Certificate.DegreeTransfer.P002.m0712), (EN.Certificate.SharedKeys.v06352, EN.Certificate.DegreeTransfer.P002.m0728), (EN.Certificate.SharedKeys.v06784, EN.Certificate.DegreeTransfer.P002.m0714), (EN.Certificate.SharedKeys.v06352, EN.Certificate.DegreeTransfer.P002.m0729), (EN.Certificate.SharedKeys.v06784, EN.Certificate.DegreeTransfer.P002.m0716), (EN.Certificate.SharedKeys.v09165, EN.Certificate.DegreeTransfer.P002.m0730), (EN.Certificate.SharedKeys.v09355, EN.Certificate.DegreeTransfer.P002.m0718), (EN.Certificate.SharedKeys.v07606, EN.Certificate.DegreeTransfer.P002.m0764), (EN.Certificate.SharedKeys.v07852, EN.Certificate.DegreeTransfer.P002.m0720), (EN.Certificate.SharedKeys.v10385, EN.Certificate.DegreeTransfer.P002.m0732), (EN.Certificate.SharedKeys.v10716, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v10385, EN.Certificate.DegreeTransfer.P002.m0748), (EN.Certificate.SharedKeys.v10716, EN.Certificate.DegreeTransfer.P002.m0724), (EN.Certificate.SharedKeys.v11253, EN.Certificate.DegreeTransfer.P002.m0734), (EN.Certificate.SharedKeys.v11478, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01437 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-46457) 4194304, #[(⟨5, 62, 4, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 62, 4, 5, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 126, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 254, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 766, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1751, 7, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 926, 7, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 1917, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 2013, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01444, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v04125, EN.Certificate.DegreeTransfer.P002.m0711), (EN.Certificate.SharedKeys.v04370, EN.Certificate.DegreeTransfer.P002.m0712), (EN.Certificate.SharedKeys.v05662, EN.Certificate.DegreeTransfer.P002.m0713), (EN.Certificate.SharedKeys.v06784, EN.Certificate.DegreeTransfer.P002.m0714), (EN.Certificate.SharedKeys.v05662, EN.Certificate.DegreeTransfer.P002.m0715), (EN.Certificate.SharedKeys.v06784, EN.Certificate.DegreeTransfer.P002.m0716), (EN.Certificate.SharedKeys.v08474, EN.Certificate.DegreeTransfer.P002.m0717), (EN.Certificate.SharedKeys.v09355, EN.Certificate.DegreeTransfer.P002.m0718), (EN.Certificate.SharedKeys.v07284, EN.Certificate.DegreeTransfer.P002.m0719), (EN.Certificate.SharedKeys.v07852, EN.Certificate.DegreeTransfer.P002.m0720), (EN.Certificate.SharedKeys.v10041, EN.Certificate.DegreeTransfer.P002.m0721), (EN.Certificate.SharedKeys.v10716, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v10041, EN.Certificate.DegreeTransfer.P002.m0723), (EN.Certificate.SharedKeys.v10716, EN.Certificate.DegreeTransfer.P002.m0724), (EN.Certificate.SharedKeys.v11074, EN.Certificate.DegreeTransfer.P002.m0725), (EN.Certificate.SharedKeys.v11478, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01437 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (2687147) 67108864, #[(⟨5, 62, 4, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 62, 4, 5, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 693, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1788, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 7, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1916, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2012, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01439, EN.Certificate.DegreeTransfer.P002.m0745), (EN.Certificate.SharedKeys.v05040, EN.Certificate.DegreeTransfer.P002.m0751), (EN.Certificate.SharedKeys.v05662, EN.Certificate.DegreeTransfer.P002.m0713), (EN.Certificate.SharedKeys.v06352, EN.Certificate.DegreeTransfer.P002.m0728), (EN.Certificate.SharedKeys.v06784, EN.Certificate.DegreeTransfer.P002.m0714), (EN.Certificate.SharedKeys.v07453, EN.Certificate.DegreeTransfer.P002.m0736), (EN.Certificate.SharedKeys.v08474, EN.Certificate.DegreeTransfer.P002.m0717), (EN.Certificate.SharedKeys.v09165, EN.Certificate.DegreeTransfer.P002.m0730), (EN.Certificate.SharedKeys.v09355, EN.Certificate.DegreeTransfer.P002.m0718), (EN.Certificate.SharedKeys.v09787, EN.Certificate.DegreeTransfer.P002.m0737), (EN.Certificate.SharedKeys.v10041, EN.Certificate.DegreeTransfer.P002.m0721), (EN.Certificate.SharedKeys.v10385, EN.Certificate.DegreeTransfer.P002.m0732), (EN.Certificate.SharedKeys.v10716, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v10963, EN.Certificate.DegreeTransfer.P002.m0738), (EN.Certificate.SharedKeys.v11074, EN.Certificate.DegreeTransfer.P002.m0725), (EN.Certificate.SharedKeys.v11253, EN.Certificate.DegreeTransfer.P002.m0734), (EN.Certificate.SharedKeys.v11478, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (2687147) 67108864, #[(⟨5, 62, 4, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 62, 4, 5, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 693, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1788, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 7, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1916, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2012, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01437 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-2276225) 67108864, #[(⟨5, 62, 4, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 62, 4, 5, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 922, 7, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 7, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 1916, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1885, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 1917, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 2012, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01438, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v07082, EN.Certificate.DegreeTransfer.P002.m0741), (EN.Certificate.SharedKeys.v07284, EN.Certificate.DegreeTransfer.P002.m0719), (EN.Certificate.SharedKeys.v07606, EN.Certificate.DegreeTransfer.P002.m0764), (EN.Certificate.SharedKeys.v07852, EN.Certificate.DegreeTransfer.P002.m0720), (EN.Certificate.SharedKeys.v09787, EN.Certificate.DegreeTransfer.P002.m0737), (EN.Certificate.SharedKeys.v10041, EN.Certificate.DegreeTransfer.P002.m0721), (EN.Certificate.SharedKeys.v10385, EN.Certificate.DegreeTransfer.P002.m0732), (EN.Certificate.SharedKeys.v10716, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v09787, EN.Certificate.DegreeTransfer.P002.m0759), (EN.Certificate.SharedKeys.v10041, EN.Certificate.DegreeTransfer.P002.m0723), (EN.Certificate.SharedKeys.v10385, EN.Certificate.DegreeTransfer.P002.m0748), (EN.Certificate.SharedKeys.v10716, EN.Certificate.DegreeTransfer.P002.m0724), (EN.Certificate.SharedKeys.v10963, EN.Certificate.DegreeTransfer.P002.m0738), (EN.Certificate.SharedKeys.v11074, EN.Certificate.DegreeTransfer.P002.m0725), (EN.Certificate.SharedKeys.v11253, EN.Certificate.DegreeTransfer.P002.m0734), (EN.Certificate.SharedKeys.v11478, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01300 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-232885) 67108864, #[(⟨5, 62, 1, 2, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 62, 1, 2, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 126, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 254, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 766, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1751, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 926, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 1917, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 2013, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 7, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01307, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v04077, EN.Certificate.DegreeTransfer.P002.m0711), (EN.Certificate.SharedKeys.v04328, EN.Certificate.DegreeTransfer.P002.m0712), (EN.Certificate.SharedKeys.v05501, EN.Certificate.DegreeTransfer.P002.m0713), (EN.Certificate.SharedKeys.v06673, EN.Certificate.DegreeTransfer.P002.m0714), (EN.Certificate.SharedKeys.v05501, EN.Certificate.DegreeTransfer.P002.m0715), (EN.Certificate.SharedKeys.v06673, EN.Certificate.DegreeTransfer.P002.m0716), (EN.Certificate.SharedKeys.v08346, EN.Certificate.DegreeTransfer.P002.m0717), (EN.Certificate.SharedKeys.v09227, EN.Certificate.DegreeTransfer.P002.m0718), (EN.Certificate.SharedKeys.v07255, EN.Certificate.DegreeTransfer.P002.m0719), (EN.Certificate.SharedKeys.v07792, EN.Certificate.DegreeTransfer.P002.m0720), (EN.Certificate.SharedKeys.v09866, EN.Certificate.DegreeTransfer.P002.m0721), (EN.Certificate.SharedKeys.v10485, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v09866, EN.Certificate.DegreeTransfer.P002.m0723), (EN.Certificate.SharedKeys.v10485, EN.Certificate.DegreeTransfer.P002.m0724), (EN.Certificate.SharedKeys.v11005, EN.Certificate.DegreeTransfer.P002.m0725), (EN.Certificate.SharedKeys.v11431, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 0 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

noncomputable def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15]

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

end EN.Certificate.ReplayDegreeRows.Rows02800
end
