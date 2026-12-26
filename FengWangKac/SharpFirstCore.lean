import FengWangKac.SharpFirstParticle
import FengWangKac.SharpFirstReference
import FengWangKac.SharpFirstJoint
import FengWangKac.SharpFirstCalculus
import FengWangKac.SharpFirstUniform
import FengWangKac.SharpSmoothTransferData

/-! # Compact entropy increments along the two weak evolutions -/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff
namespace FengWangKac.Sharp.First

structure Evolution {n : ℕ} (hn : 1 ≤ n) (P : ℝ → Configuration n → ℝ)
    (A : ℝ → Configuration n → Configuration n) (g f : ℝ → Velocity → ℝ)
    (J : ℝ → Velocity → Velocity) (T : ℝ) : Prop where
  scores : ScoreLaw P A T
  initial : P 0 =ᵐ[volume] tensorDensity (f 0)
  transfer : ∀ t, 0 ≤ t → TransferLaw (P t) (f t)
  regular : FirstRegular hn P g
  positive : ∀ t, 0 ≤ t → PositiveDensity (f t)
  spatial : Spatial 2 f
  flow : Flow f J

variable {n : ℕ} {hn : 1 ≤ n} {P : ℝ → Configuration n → ℝ}
  {A : ℝ → Configuration n → Configuration n} {g f : ℝ → Velocity → ℝ}
  {J : ℝ → Velocity → Velocity} {T : ℝ} {χ : Velocity → ℝ}

def localRate (P : ℝ → Configuration n → ℝ) (A : ℝ → Configuration n → Configuration n)
    (g f : ℝ → Velocity → ℝ) (J : ℝ → Velocity → Velocity) (χ : Velocity → ℝ) (s : ℝ) :=
  weakRate (P s) (A s) (localSlope χ g f s) + referenceRate (J s) (localOffset χ g f s)

theorem Evolution.data (h : Evolution hn P A g f J T) (t : ℝ) (ht : 0 ≤ t) :
    Integrable (g t) ∧ (∀ v, 0 ≤ g t v) ∧ (∫ v, g t v) = 1 := by
  obtain ⟨hi,ha,he⟩ := oneVelocity_data hn (h.transfer t ht).pair (h.positive t ht)
  have hr := h.regular.repr t ht
  refine ⟨hi.congr hr.symm,?_,(integral_congr_ae hr).trans he⟩
  have hw : (fun v => min 0 (g t v)) =ᵐ[volume] (fun _ => 0) := by
    filter_upwards [hr,ha] with v hv hu
    exact min_eq_left (hv.symm ▸ hu)
  intro v
  exact min_eq_left_iff.mp (congrFun (Measure.eq_of_ae_eq hw
    (continuous_const.min (h.regular.smooth t ht).continuous) continuous_const) v)

theorem Evolution.value_integrable (h : Evolution hn P A g f J T) (t : ℝ) (ht : 0 ≤ t) :
    Integrable (fun v => value (g t v) (f t v)) :=
  (compare hn (h.transfer t ht).pair (h.positive t ht) (h.regular.repr t ht)).1

set_option maxHeartbeats 500000 in
theorem Evolution.local_chain (h : Evolution hn P A g f J T) (ht : 0 ≤ T)
    (hχ : ∀ v, 0 ≤ χ v) (hc : ContDiff ℝ ∞ χ) (hk : HasCompactSupport χ) :
    IntervalIntegrable (localRate P A g f J χ) volume 0 T ∧
    ∀ t ∈ Icc 0 T, localValue χ (g t) (f t) - localValue χ (g 0) (f 0) ≤
      ∫ s in (0:ℝ)..t, localRate P A g f J χ s := by
  obtain ⟨ha,hb⟩ := spatial_tests (spatial_of_regular h.regular 2) h.spatial
    (fun t ht => (h.data t ht).2.1) (fun t ht => (h.positive t ht).pos) hc
  have hψ := ha.family hk.isCompact (fun t _ v hv =>
    subset_tsupport χ (show χ v ≠ 0 from fun hx => hv (by simp [localSlope,hx]))) T
  have hθ := hb.family hk.isCompact (fun t _ v hv =>
    subset_tsupport χ (show χ v ≠ 0 from fun hx => hv (by simp [localOffset,hx]))) T
  have hu := First.local_chain (g := g) (f := f) ht hχ hc.continuous hk
    (fun t hu => ⟨(h.data t hu.1).1,ae_of_all _ (h.data t hu.1).2.1⟩)
    (fun t hu => h.positive t hu.1) (fun t hu => h.value_integrable t hu.1) hψ hθ
    (h.scores.particle ht (fun t hu => (h.transfer t hu).exchangeable) h.regular.repr hψ)
    (h.flow.reference hθ)
  exact hu

end FengWangKac.Sharp.First
