import FengWangKac.BoltzmannTailRegularityUniform

/-! # Uniform decay of the physical collision integral at large times -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace TailRegularity
open LocalMass LocalMass.Interior LocalMass.Interior.Bootstrap
open LocalMass.Interior.Bootstrap.Flow
open Appendix.ClassicalUpgrade hiding sample
open Spatial Comparison EndpointStrip
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {X Y : ℝ}
variable {k : ℕ} {j κ c₀ : ℝ} {H N Z G E P Q p q θ ξ α₀ β₀ δ₀ : ℝ}
variable {h y z x₁ v₁ w₁ : Velocity} {J J' : Spin} {ψ χ : Velocity → ℝ}
variable {F : Spin × Velocity → ℝ} {U : Velocity → ℝ} {A₀ : Spin → ℝ}
variable {e e' σ : Direction} {L₀ V W : Frame} {H₀ : Velocity → ℝ}
open Partial Partial.Smoothing

theorem uniform_source (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hd : δ ∈ Ioo ν₀ 1) (hK : 1 ≤ K) (hp : Spatial.Pointwise b γ ν₀ δ u (Ici T) K) (hε : 0 < ε) :
    ∀ᶠ t in atTop, ∀ x, |source b γ u t x| ≤ ε := by
  let q := temporalOrder (δ-ν₀) ν₀
  have hq : 0 < q := temporalOrder_pos (sub_pos.mpr hd.1) (hd.1.trans hd.2)
  obtain ⟨r,hr,h₁⟩ := ((eventually_mem_set.mpr (Ioc_mem_nhdsGT zero_lt_one)).and
    (small_cost hq (half_pos hε) K)).exists
  have hr' : 0 < r := hr.1
  obtain ⟨s,hs⟩ := eventually_atTop.1
    (uniform_density hl hb hd hK hp (by positivity : 0 < r*ε/4))
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop s] with t ht ht'
  intro x
  have hm (y) (hy : t ≤ y) := (hp.collision y (ht.trans hy) x).2
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope (fun y => field u y x)
    (fun y => source b γ u y x) (lt_add_of_pos_right t hr')
    (fun y hy => (hm _ hy.1).continuousAt.continuousWithinAt) (fun y hy => hm y hy.1.le)
  have h₂ : |source b γ u z x| ≤ ε/2 := by
    rw [he,add_sub_cancel_left,abs_div,abs_of_pos hr',div_le_iff₀ hr']
    have hu := abs_le.mp (hs t ht' x)
    have hv := abs_le.mp (hs (t+r) (ht'.trans (le_add_of_nonneg_right hr'.le)) x)
    rw [abs_le]
    constructor <;> linarith only [hu.1,hu.2,hv.1,hv.2]
  have h₃ := (hp.regularity t ht z (ht.trans hz.1.le) x x).2
  rw [sub_self,norm_zero,Real.zero_rpow (sub_pos.mpr hd.1).ne',
    max_eq_right (by positivity),abs_of_neg (sub_neg.mpr hz.1)] at h₃
  have h₄ : |source b γ u t x - source b γ u z x| ≤ ε/2 :=
    h₃.trans ((mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by linarith [hz.1]) (by linarith [hz.2]) hq.le)
      (zero_le_one.trans hK)).trans h₁)
  linarith only [abs_sub_abs_le_abs_sub (source b γ u t x) (source b γ u z x),h₂,h₄]

theorem uniform_relaxation (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ ≤ -2) :
    ∃ T > (0:ℝ), ∃ δ ∈ Ioo ν₀ 1, ∃ K ≥ (1:ℝ),
      Spatial.Pointwise b γ ν₀ δ u (Ici T) K ∧
      TendstoUniformly (field u) (equilibriumDensity f) atTop ∧
      TendstoUniformly (source b γ u) (fun _ => 0) atTop := by
  obtain ⟨T,hT,δ,hd,K,hK,hp⟩ := pointwise hl hb hc
  refine ⟨T,hT,δ,hd,K,hK,hp,Metric.tendstoUniformly_iff.mpr ?_,Metric.tendstoUniformly_iff.mpr ?_⟩
  · intro ε hε
    filter_upwards [uniform_density hl hb hd hK hp (half_pos hε)] with t ht
    intro x
    rw [dist_comm,Real.dist_eq]
    exact (ht x).trans_lt (half_lt_self hε)
  intro ε hε
  filter_upwards [uniform_source hl hb hd hK hp (half_pos hε)] with t ht
  intro x
  rw [dist_comm,Real.dist_eq,sub_zero]
  exact (ht x).trans_lt (half_lt_self hε)

end TailRegularity
end FengWangKac.Boltzmann.Continuation.Viscosity
