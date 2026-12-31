import FengWangKac.BoltzmannHSEahIntegrated

/-! # Local interactions controlled by the vanishing mass envelope -/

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

variable {p q : Pair} {δ₀ R₀ C₀ C₁ κ₀ : ℝ}
open Fisher.LocalCap

def reaction (b : Angular) (γ X : ℝ) (ψ f : Velocity → ℝ) (x w : Velocity) :=
  gate X x * (∫ v, f v * effect b γ ψ x (v,w))

theorem reaction_eq (b : Angular) (γ X : ℝ) (ψ f : Velocity → ℝ) (x w : Velocity) :
    f w * reaction b γ X ψ f x w = gate X x * (∫ v, tested b γ ψ f x (v,w)) := by
  rw [reaction,mul_left_comm,← integral_const_mul]
  apply congrArg (gate X x * ·)
  exact integral_congr_ae (ae_of_all _ fun v => by unfold tested product; dsimp; ring)

theorem reaction_int (hb : Charges b ν₀ G) (hγ : γ = -2-2*ν₀)
    (hf : Slice f ν₀ X B P) (hp : Probe r ψ) (x : Velocity) :
    Integrable (fun w => f w * reaction b γ X ψ f x w) := by
  simp_rw [reaction_eq]
  exact (tested_int hb hγ hf hp x).integral_prod_right.const_mul _

theorem reaction_formula (hb : Charges b ν₀ G) (hγ : γ = -2-2*ν₀)
    (hf : Slice f ν₀ X B P) (hp : Probe r ψ) (x : Velocity)
    (hi : Integrable (Viscosity.difference f) (full b γ).law) :
    gate X x * (∫ v, ψ (v-x) * flux b γ f v) =
      ∫ w, f w * reaction b γ X ψ f x w := by
  simp_rw [reaction_eq]
  rw [integral_const_mul,weak_formula hb hγ hf hp x hi]
  exact congrArg (gate X x * ·) (integral_prod_symm _ (tested_int hb hγ hf hp x))

theorem near_absolute (hb : Charges b ν₀ G) (hγ : γ = -2-2*ν₀)
    (hf : Slice f ν₀ X B P) (hp : Probe r ψ) (hη : 0 < η)
    (hL : 1 ≤ L) (hx : ‖x‖ ≤ X) (hs : 16*L*r ≤ 1) :
    Expected (volume.prod (volume.restrict (closedBall x (L*r))))
      (fun p => |r^ν₀ * tested b γ ψ f x p|)
      ((∫ v in closedBall x (16*L*r), f v) * G * nearby f γ ν₀ X B P L η r) := by
  let A := closedBall x (16*L*r)
  have hi : Expected volume (fun v => A.indicator f v * G * nearby f γ ν₀ X B P L η r)
      ((∫ v in A, f v) * G * nearby f γ ν₀ X B P L η r) :=
    ⟨((hf.basic.integrable.indicator measurableSet_closedBall).mul_const _).mul_const _,
      by rw [integral_mul_const,integral_mul_const,integral_indicator measurableSet_closedBall]⟩
  refine Fisher.Temporal.joint (measurable_const.mul (tested_meas hf.basic b γ hp x)).abs
    (fun _ => abs_nonneg _) hi (ae_of_all _ fun v => ?_)
  by_cases hv : v ∈ A
  · rw [indicator_of_mem hv]
    refine nearby_tested hb hγ hf hp hη hL hx ?_
    rw [show A = closedBall x (16*L*r) from rfl,mem_closedBall,dist_eq_norm] at hv
    linarith [norm_sub_norm_le v x]
  rw [indicator_of_notMem hv,zero_mul,zero_mul]
  have he : (fun w => |r^ν₀ * tested b γ ψ f x (v,w)|)
      =ᵐ[volume.restrict (closedBall x (L*r))] (fun _ => (0:ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with w hw
    rw [tested_support hb.folded hp hL γ hw hv,mul_zero,abs_zero]
  exact ⟨(integrable_zero _ _ _).congr he.symm,(integral_congr_ae he).trans_le (by simp)⟩

def near_cost (L G : ℝ) := 5120*(16*L)^3*G

theorem near_reaction (hb : Charges b ν₀ G) (hγ : γ = -2-2*ν₀)
    (hf : Slice f ν₀ X B P) (hp : Probe r ψ) (hc : Cap f X r B Z) (hη : 0 < η)
    (hL : 1 ≤ L) (hx : ‖x‖ ≤ X) (hs : 32*L*r ≤ √r) (hu : √r ≤ 1) :
    r^ν₀ * (∫ w in closedBall x (L*r), f w * reaction b γ X ψ f x w) ≤
      near_cost L G * Z * nearby f γ ν₀ X B P L η r := by
  have hr := hp.radius
  have hG := hb.size
  have hi := near_absolute hb hγ hf hp hη hL hx (by linarith [Real.sqrt_nonneg r])
  have hh := from_abs (measurable_const.mul (tested_meas hf.basic b γ hp x))
    hi.integrable
  have ht := (le_abs_self _).trans (abs_integral_le_integral_abs.trans hi.le)
  rw [integral_prod_symm _ hh] at ht
  simp_rw [reaction_eq,integral_const_mul]
  rw [mul_left_comm]
  simp_rw [integral_const_mul] at ht
  refine (mul_le_mul_of_nonneg_left ht (gate_nn X x)).trans ?_
  have hn := nearby_nn hf hr hη hL γ
  have hk := hc.remote hf (by linarith : 1 ≤ 16*L) (by linarith) x
  rw [← mul_assoc,← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk
    (zero_le_one.trans hG)) hn).trans_eq (by unfold near_cost; ring)

end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
