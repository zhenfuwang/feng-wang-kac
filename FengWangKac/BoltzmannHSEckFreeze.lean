import FengWangKac.BoltzmannHSEckWideRate

/-! # Freezing the small-angle sector at the center of a translated probe -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LocalMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}

variable {p q : Pair} {δ₀ R₀ C₀ C₁ κ : ℝ}
open Fisher.LocalCap
namespace Frozen
def grazing (b : Angular) (γ s : ℝ) (ψ f : Velocity → ℝ) (x w : Velocity) :=
  ‖x-w‖^γ * (∫ σ, brief b (incoming (x,w)) s σ * step (1+‖x‖) ψ f x w σ ∂surface)

theorem gate_unit (x : Velocity) : gate (1+‖x‖) x = 1 := by
  rw [gate,loc_one (by linarith),one_pow]

theorem grazing_eq (hb : Charges b ν₀ G) (hf : Density f) (hp : Probe r ψ)
    (hs : 0 < s) (γ : ℝ) (x w : Velocity) :
    grazing b γ s ψ f x w = ∫ v, f v * ∫ σ, still b γ s ψ x w v σ ∂surface := by
  rw [grazing,← fixed_formula hb hp hf γ _ _ _ hs,fixedRate,gate_unit,one_mul]

theorem freeze_cost (hb : Charges b ν₀ G) (hf : Density f) (hp : Probe r ψ)
    (hγ : γ ∈ Icc (-3:ℝ) 0) (hA : 1 ≤ A) (hd : 16*A*r ≤ ‖x-w‖)
    (hc : (∫ v in closedBall x (8*A*r), f v) ≤ Z) :
    let s := A*r/‖x-w‖
    Expected volume (fun v => |f v * portion (minor b s) γ ψ x (v,w) -
      f v * (∫ σ, still b γ s ψ x w v σ ∂surface)|)
      (Z * (11264*A*‖x-w‖^γ) * (G*s^(1-ν₀))) := by
  intro s
  have hG := hb.size
  have hr := hp.radius
  have hd' : 0 < ‖x-w‖ := (show 0 < 16*A*r by positivity).trans_le hd
  have hs : 0 < s := by unfold s; positivity
  have hm : Measurable (fun v => f v * portion (minor b s) γ ψ x (v,w)) :=
    hf.measurable.mul (((minor_part _ _).measurable hp γ x).comp
      (measurable_id.prodMk measurable_const))
  have hn : Measurable (fun v => f v * ∫ σ, still b γ s ψ x w v σ ∂surface) :=
    hf.measurable.mul ((still_meas hp b γ s x w).stronglyMeasurable.integral_prod_right'.measurable)
  have he : Expected volume ((closedBall x (8*A*r)).indicator f) Z :=
    ⟨hf.integrable.indicator measurableSet_closedBall,
      (integral_indicator measurableSet_closedBall).trans_le hc⟩
  let Q := 11264*A*‖x-w‖^γ
  let R := G*s^(1-ν₀)
  have h₀ : 0 ≤ Q := by unfold Q; positivity
  have h₁ : 0 ≤ R := by unfold R; positivity
  refine (((he.scale h₀).scale h₁).mono (hm.sub hn).abs (fun _ => abs_nonneg _)
    (fun v => ?_)).trans (le_of_eq (by unfold Q R; ring))
  rw [← mul_sub,abs_mul,abs_of_nonneg (hf.nonneg _)]
  refine (mul_le_mul_of_nonneg_left (local_freeze hb hp hγ hA hd v) (hf.nonneg v)).trans_eq ?_
  by_cases hv : v ∈ closedBall x (8*A*r)
  · rw [indicator_of_mem hv,indicator_of_mem hv]
    unfold Q R s
    ring
  rw [indicator_of_notMem hv,indicator_of_notMem hv]
  ring

theorem freeze (hb : Charges b ν₀ G) (hf : Density f) (hp : Probe r ψ)
    (hγ : γ ∈ Icc (-3:ℝ) 0) (hA : 1 ≤ A) (hd : 16*A*r ≤ ‖x-w‖)
    (hc : (∫ v in closedBall x (8*A*r), f v) ≤ Z) :
    let s := A*r/‖x-w‖
    Integrable (fun v => f v * portion (minor b s) γ ψ x (v,w)) ∧
    (∫ v, f v * portion (minor b s) γ ψ x (v,w)) - grazing b γ s ψ f x w ≤
      Z * (11264*A*‖x-w‖^γ) * (G*s^(1-ν₀)) := by
  intro s
  have hr := hp.radius
  have hd' : 0 < ‖x-w‖ := (show 0 < 16*A*r by positivity).trans_le hd
  have hs : 0 < s := by unfold s; positivity
  have hm : Measurable (fun v => f v * portion (minor b s) γ ψ x (v,w)) :=
    hf.measurable.mul (((minor_part _ _).measurable hp γ x).comp
      (measurable_id.prodMk measurable_const))
  have hn : Measurable (fun v => f v * ∫ σ, still b γ s ψ x w v σ ∂surface) :=
    hf.measurable.mul ((still_meas hp b γ s x w).stronglyMeasurable.integral_prod_right'.measurable)
  have he := freeze_cost hb hf hp hγ hA hd hc
  have hi := from_abs (hm.sub hn) he.integrable
  have hj := fixed_int hb hp hf hs γ x w
  have hk := (hi.add hj).congr (ae_of_all _ fun z => sub_add_cancel _ _)
  refine ⟨hk,?_⟩
  rw [grazing_eq hb hf hp hs,← integral_sub hk hj]
  exact ((le_abs_self _).trans abs_integral_le_integral_abs).trans he.le

end Frozen
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
