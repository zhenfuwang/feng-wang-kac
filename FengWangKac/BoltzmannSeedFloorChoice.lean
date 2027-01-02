import FengWangKac.BoltzmannSeedFloorCenter

/-! # A positive lower bound in mean on a ball with uniform radius -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace SpatialFloor
open Fisher.LocalCap
open Sharp.Rosenthal Spread Decay Partial Appendix.Regularized

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {Q N₀ R₀' H₀ θ₀' ξ₀ V E E₀ F₁ G₀ U₀ : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {L₀ A₁ J₀ P₁ Y₀ b₁ u₀ H₁ H₂ H₃ δ₁ : ℝ}
variable {d₂ d₃ j₁ k₁ μ₁ μ₂ e₁ e₂ e₃ p₁ p₂ p₃ z₁ z₂ r₁ : ℝ}

variable {X₁ ν₁ Y₁ D₁ : ℝ}
namespace Seed
open Relaxation

theorem relative (hf : Density f) (hm : 0 < m)
    (hy : 2*m ≤ f y) (h : osc f r y ≤ π/192*r^3*f y) :
    (∫ v, deficit f y r m v) ≤ π*m/96*r^3 := by
  have hy' := (by positivity : 0 < 2*m).trans_le hy
  apply le_of_mul_le_mul_left _ hy'
  have hi : IntegrableOn (fun z => |f (y-z)-f y|) (closedBall (0:Velocity) (3*r)) := by
    have hc : IntegrableOn (fun _ => f y) (closedBall (0:Velocity) (3*r)) :=
      integrableOn_const measure_closedBall_lt_top.ne
    exact (((integrable_comp_sub_left f y).mpr hf.integrable).integrableOn.sub' hc).abs
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*m)).trans_eq (by ring))
  rw [← integral_sub_left_eq_self (deficit f y r m) volume y,← integral_const_mul,osc,
    ← integral_const_mul,← integral_indicator measurableSet_closedBall]
  refine integral_mono (((integrable_comp_sub_left _ y).mpr (deficit_int hf y r m)).const_mul _)
    ((integrable_indicator_iff measurableSet_closedBall).mpr (hi.const_mul _)) ?_
  intro z
  have he : y-z ∈ closedBall y (3*r) ↔ z ∈ closedBall (0:Velocity) (3*r) := by
    simp [mem_closedBall,dist_eq_norm]
  dsimp only [deficit]
  by_cases hz : z ∈ closedBall (0:Velocity) (3*r)
  · rw [indicator_of_mem hz,indicator_of_mem (he.mpr hz),mul_max_of_nonneg _ _ hy'.le]
    refine max_le ?_ (by rw [mul_zero]; positivity)
    linarith only [mul_le_mul_of_nonneg_right hy (hf.nonneg (y-z)),
      mul_le_mul_of_nonneg_left (neg_le_abs (f (y-z)-f y)) (by positivity : 0 ≤ 2*m)]
  rw [indicator_of_notMem hz,indicator_of_notMem (mt he.mp hz),mul_zero]

theorem choose (hI : 0 < I) :
    ∃ R ≥ (1:ℝ), ∃ r ∈ Ioc (0:ℝ) 1, ∃ m ∈ Ioc (0:ℝ) 1,
      ∀ ⦃c C a A L : ℝ⦄ ⦃f : Velocity → ℝ⦄, LogSlice f c C a A L →
      Fisher.information f ≤ I → moment 2 f ≤ I →
      ∃ y : Velocity, ‖y‖ ≤ R ∧ (∫ v, deficit f y r m v) ≤ π*m/96*r^3 := by
  let R := 1+2*I
  have hR : 0 < R := by unfold R; positivity
  obtain ⟨r,hr,ha⟩ := ((show ∀ᶠ r in 𝓝[>] 0, r ∈ Ioc (0:ℝ) 1 from Ioc_mem_nhdsGT one_pos).and
    (small_cost one_pos (by positivity : 0 < π/192) (8*(π*4/3*3^3)*3*(1+I)))).exists
  rw [Real.rpow_one] at ha
  let m := min 1 (1/8/(π*4/3*R^3*2))
  have hm : m ∈ Ioc (0:ℝ) 1 := ⟨by unfold m; positivity,min_le_left _ _⟩
  refine ⟨R,by unfold R; linarith,r,hr,m,hm,?_⟩
  intro c C a A L f hf h h₂
  have ht := Relaxation.translation (Appendix.slice_c1 hf) (Fisher.Temporal.slope_expected hf h)
  have hc := central hf hR (by unfold R; linarith)
  have hd : Density f := ⟨hf.continuous.measurable,fun v => (hf.density.pos v).le,
    hf.density.integrable,hf.density.mass⟩
  have hm' : m ≤ 1/8/(π*4/3*R^3*2) := min_le_right _ _
  rw [le_div_iff₀' (by positivity)] at hm'
  obtain ⟨y,hy,hy',hh⟩ := center hd hR hm.1 hr.1 hc (by linarith only [hm']) (by positivity)
    ht (by positivity : 0 < π/192) (by linarith only [ha])
  exact ⟨y,hy,relative hd hm.1 hy' hh⟩

end Seed
end SpatialFloor
end FengWangKac.Boltzmann.Continuation.Viscosity
