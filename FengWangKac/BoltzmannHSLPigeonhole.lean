import FengWangKac.BoltzmannHSLMass

/-! # A cluster of separated pairs with nearby centers -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace HSL

variable {v w x y z p h d v₀ y₀ x₀ : Velocity} {e σ : Direction} {f g ψ : Velocity → ℝ}
variable {u : ℝ → Velocity → ℝ} {A B C D E K L M R T a b c m r s t δ ε ρ τ η : ℝ}


def apart (δ : ℝ) := {q : Pair | 8*δ ≤ speed q}

def cluster (y₀ : Velocity) (δ : ℝ) :=
  apart δ ∩ {q : Pair | ‖center q - y₀‖ ≤ δ/2}

theorem apart_meas (δ : ℝ) : MeasurableSet (apart δ) :=
  measurableSet_le measurable_const continuous_speed.measurable

theorem cluster_meas (y₀ : Velocity) (δ : ℝ) : MeasurableSet (cluster y₀ δ) :=
  (apart_meas δ).inter (measurableSet_le
    (continuous_center.measurable.sub measurable_const).norm measurable_const)

theorem apart_mass (hf : Dispersed f B δ) :
    1/4 ≤ ∫ q : Pair in apart δ, product f f q := by
  have hi : Integrable (product f f) := hf.toPiece.integrable.mul_prod hf.toPiece.integrable
  have hj := hi.indicator (apart_meas δ)
  rw [← integral_indicator (apart_meas δ),Measure.volume_eq_prod,integral_prod _ hj]
  have hl : 1/4 ≤ ∫ x, f x * (1/2) := by
    rw [integral_mul_const]
    linarith [hf.mass]
  refine hl.trans (integral_mono (hf.toPiece.integrable.mul_const _) hj.integral_prod_left ?_)
  intro x
  refine (mul_le_mul_of_nonneg_left (hf.farMass x) (hf.nonneg x)).trans_eq ?_
  rw [← integral_indicator (far_meas _ _),← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y ∈ far x δ
  · rw [indicator_of_mem hy,indicator_of_mem (show (x,y) ∈ apart δ from hy)]
    rfl
  rw [indicator_of_notMem hy,indicator_of_notMem (show (x,y) ∉ apart δ from hy),mul_zero]

theorem cluster_sum (hf : Dispersed f B δ) (S : Finset Velocity)
    (hS : closedBall (0:Velocity) B ⊆ ⋃ x ∈ S, ball x (δ/2)) :
    1/4 ≤ ∑ x ∈ S, ∫ q in cluster x δ, product f f q := by
  have hi : Integrable (product f f) := hf.toPiece.integrable.mul_prod hf.toPiece.integrable
  let F := fun x => (cluster x δ).indicator (product f f)
  have hF (x : Velocity) (_ : x ∈ S) : Integrable (F x) := hi.indicator (cluster_meas x _)
  simp_rw [← integral_indicator (cluster_meas _ δ)]
  rw [← integral_finset_sum S hF]
  have hi' := apart_mass hf
  rw [← integral_indicator (apart_meas δ)] at hi'
  refine hi'.trans (integral_mono (hi.indicator (apart_meas δ)) (integrable_finset_sum _ hF) ?_)
  intro q
  have hn (x : Velocity) (_ : x ∈ S) : 0 ≤ F x q :=
    indicator_nonneg (fun _ _ => mul_nonneg (hf.nonneg _) (hf.nonneg _)) _
  have hs := Finset.sum_nonneg hn
  by_cases hq : q ∈ apart δ
  · rw [indicator_of_mem hq]
    rcases prod_zero_or_inside hf.toPiece hf.toPiece q with hz|⟨hx,hy⟩
    · exact hz.le.trans hs
    have hm : center q ∈ closedBall (0:Velocity) B := by simpa using center_le hx hy
    obtain ⟨x,hx₁,hx₂⟩ := Set.mem_iUnion₂.mp (hS hm)
    rw [mem_ball,dist_eq_norm] at hx₂
    refine le_trans ?_ (Finset.single_le_sum hn hx₁)
    exact (indicator_of_mem (show q ∈ cluster x δ from ⟨hq,hx₂.le⟩) (product f f)).symm.le
  rw [indicator_of_notMem hq]
  exact hs

theorem uniform_cluster (B : ℝ) (hd : 0 < δ) :
    ∃ m : ℝ, 0 < m ∧ ∀ f : Velocity → ℝ, Dispersed f B δ →
      ∃ y₀ : Velocity, ‖y₀‖ ≤ B ∧ m ≤ ∫ q in cluster y₀ δ, product f f q := by
  classical
  obtain ⟨P,hP,hf,hc⟩ := (isCompact_closedBall (0:Velocity) B).finite_cover_balls
    (by positivity : 0 < δ/2)
  let S := hf.toFinset
  have he : ∀ x, x ∈ S ↔ x ∈ P := fun _ => hf.mem_toFinset
  let m : ℝ := (1/4) / (S.card+1)
  have hm : 0 < m := by unfold m; positivity
  refine ⟨m,hm,fun f h => ?_⟩
  have ht := cluster_sum h S (by simpa only [he] using hc)
  by_contra! hn
  have hb := S.sum_le_card_nsmul (fun x => ∫ q in cluster x δ, product f f q) m (fun x hx =>
    (hn x (by simpa using hP ((he x).mp hx))).le)
  have hv := ht.trans hb
  rw [nsmul_eq_mul] at hv
  have he' : (↑S.card+1)*m = 1/4 := by unfold m; field_simp
  linarith

end HSL
end FengWangKac.Boltzmann
