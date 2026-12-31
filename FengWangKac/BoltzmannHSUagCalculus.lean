import FengWangKac.BoltzmannHSUagMild

/-! # Elementary calculus for products, logarithms and square roots of time primitives -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology InnerProductSpace

namespace FengWangKac.Boltzmann.Continuation.Viscosity.TimeScore
open Fisher Fisher.Temporal JointEntropyPair Sharp Sums Appendix LongTime
open Appendix.ClassicalUpgrade

variable {c C a A L B K M R U T t s d δ ε τ γ l D ν₀ κ η ρ θ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n m r k j : ℕ} {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {W W' : Rate} {V : Configuration n} {F G : Configuration n → ℝ}
variable {p : Pair} {x : Event} {Z : ℝ → ℝ}
variable {I J : ℝ} {X : Spin}
variable {y z y₀ z₀ a₁ a₂ a₃ a₄ P E U₀ c₀ C₀ a₀ A₀ L₀ : ℝ}
variable {q h j₀ : Velocity → ℝ}



variable {H J₁ U₁ V₁ Y Z₁ Y₀ Z₀ d₁ Φ Ψ : ℝ → ℝ} {r₀ : ℝ}

namespace Primitive

theorem congr (h : Primitive H J₁ s t)
    (he : ∀ r, H r = U₁ r) (he' : ∀ r, J₁ r = V₁ r) : Primitive U₁ V₁ s t :=
  (funext he) ▸ (funext he') ▸ h

theorem add (h : Primitive H J₁ s t) (k : Primitive U₁ V₁ s t) :
    Primitive (fun r => H r + U₁ r) (fun r => J₁ r + V₁ r) s t := by
  refine ⟨h.ordered,h.integrable.add k.integrable,h.continuous.add k.continuous,
    fun a b ha hab hb => ?_⟩
  rw [intervalIntegral.integral_add (h.restrict ha hab hb).integrable
    (k.restrict ha hab hb).integrable,← h.change _ _ ha hab hb,← k.change _ _ ha hab hb]
  ring

theorem sub (h : Primitive H J₁ s t) (k : Primitive U₁ V₁ s t) :
    Primitive (fun r => H r - U₁ r) (fun r => J₁ r - V₁ r) s t := by
  refine ⟨h.ordered,h.integrable.sub k.integrable,h.continuous.sub k.continuous,
    fun a b ha hab hb => ?_⟩
  rw [intervalIntegral.integral_sub (h.restrict ha hab hb).integrable
    (k.restrict ha hab hb).integrable,← h.change _ _ ha hab hb,← k.change _ _ ha hab hb]
  ring

theorem scale (h : Primitive H J₁ s t) (M : ℝ) :
    Primitive (fun r => M * H r) (fun r => M * J₁ r) s t := by
  refine ⟨h.ordered,h.integrable.const_mul _,continuousOn_const.mul h.continuous,
    fun a b ha hab hb => ?_⟩
  rw [intervalIntegral.integral_const_mul,← h.change _ _ ha hab hb,mul_sub]

theorem add_const (h : Primitive H J₁ s t) (M : ℝ) :
    Primitive (fun r => H r + M) J₁ s t := by
  refine ⟨h.ordered,h.integrable,h.continuous.add continuousOn_const,fun a b ha hab hb => ?_⟩
  rw [← h.change _ _ ha hab hb,add_sub_add_right_eq_sub]

theorem square (h : Primitive H J₁ s t) :
    Primitive (fun r => H r ^ 2) (fun r => J₁ r * (2 * H r)) s t := by
  apply h.chain (Φ := fun x => x^2) (Ψ := fun x => 2*x)
  · intro r hr
    simpa using (hasDerivAt_pow 2 (H r))
  exact continuousOn_const.mul h.continuous

theorem mul (h : Primitive H J₁ s t) (k : Primitive U₁ V₁ s t) :
    Primitive (fun r => H r * U₁ r) (fun r => J₁ r * U₁ r + H r * V₁ r) s t :=
  ((((h.add k).square).sub (h.sub k).square).scale (1/4)).congr
    (fun _ => by ring) (fun _ => by ring)

theorem log (h : Primitive H J₁ s t) (hp : ∀ r ∈ Icc s t, 0 < H r) :
    Primitive (fun r => Real.log (H r)) (fun r => J₁ r / H r) s t := by
  have hd := h.chain (Φ := Real.log) (Ψ := fun x => x⁻¹)
    (fun _ hr => Real.hasDerivAt_log (hp _ hr).ne')
    (h.continuous.inv₀ (fun _ hr => (hp _ hr).ne'))
  exact hd.congr (fun _ => rfl) (fun _ => (div_eq_mul_inv _ _).symm)

theorem sqrt (h : Primitive H J₁ s t) (hp : ∀ r ∈ Icc s t, 0 < H r) :
    Primitive (fun r => √(H r)) (fun r => J₁ r / (2*√(H r))) s t := by
  have hd := h.chain (Φ := Real.sqrt) (Ψ := fun x => (2 * √x)⁻¹)
    (fun _ hr => by simpa only [one_div] using Real.hasDerivAt_sqrt (hp _ hr).ne')
    ((continuousOn_const.mul h.continuous.sqrt).inv₀
      (fun _ hr => (mul_pos zero_lt_two (Real.sqrt_pos.mpr (hp _ hr))).ne'))
  exact hd.congr (fun _ => rfl) (fun _ => (div_eq_mul_inv _ _).symm)

end Primitive

end FengWangKac.Boltzmann.Continuation.Viscosity.TimeScore
