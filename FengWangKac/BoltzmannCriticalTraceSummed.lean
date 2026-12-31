import FengWangKac.BoltzmannCriticalTraceLogarithm

/-! # A sufficient spatial summability condition above exponent one -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace CriticalTrace
open LocalMass LocalMass.Interior CapMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ₀ γ' W : ℝ}
variable {z y h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
open Partial
variable {b' : Angular} {γ₂ τ₁ Y₀ Z₀ j₀ : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {F₁ G₁ : Ω → ℝ}
variable {p₁ p₂ α₁ θ₁ J₁ K₁ M₁ q₁ h δ₁ z₁ z₂ : ℝ} {Z₁ : ℝ → ℝ}
variable {χ η₁ a₁ ℓ z₀' X₁ J₂ θ₂ ι₁ ι₂ P₁ : ℝ} {ξ₁ : Velocity}
open Partial.Smoothing
variable {π₁ : CapMass.Powers κ ν₀ j}
variable {P₃ : ℕ → ℝ} {d₂ b₁ V W₁ E Q Y₁ K₂ L₀ L₁ : ℝ}
open LocalMass.Kato
open LocalMass.Kato.InteriorTrace
open MassTime (radius_pos radius_one twice)
variable {W₂ : ℕ → ℝ} {N₂ : ℕ}

def Summed (f : Velocity → ℝ) (κ : ℝ) (n : ℕ) (q : ℝ) :=
  ∃ W : ℕ → ℝ, (∀ i, 0 ≤ W i) ∧ (∀ i, Light f (MassTime.radius i) κ (W i) n) ∧
    Summable (fun i => W i ^ q)

theorem Summed.thin (h : Summed f κ n (index m)) : Thin f κ n m := by
  obtain ⟨W,hw,hh,h⟩ := h
  refine ⟨W,hw,hh,fun ε C he hc => ?_⟩
  obtain ⟨N,hN⟩ := exists_nat_gt (exp (C*(∑' i, W i ^ index m))/ε)
  have hn : 0 < (N:ℝ) := lt_trans (by positivity) hN
  refine ⟨N,by exact_mod_cast hn,?_⟩
  have hs := h.sum_le_tsum (Finset.range N)
    (fun i _ => Real.rpow_nonneg (hw i) (index m))
  exact (mul_le_mul_of_nonneg_left hs hc.le).trans_lt
    ((Real.lt_log_iff_exp_lt (mul_pos he hn)).mpr ((div_lt_iff₀' he).mp hN))

theorem geometric (hC : 0 < C) (he : 0 < E) (hq : 0 < q) :
    Summable (fun i => (C*(MassTime.radius i)^E)^q) := by
  have hs := (summable_geometric_of_lt_one
    (by positivity : 0 ≤ (1/2:ℝ)^(E*q)) (Real.rpow_lt_one
      (by norm_num) (by norm_num) (mul_pos he hq))).mul_left (C^q)
  refine hs.congr (fun i => ?_)
  dsimp only
  rw [Real.mul_rpow hC.le (Real.rpow_nonneg (radius_pos _).le _),
    ← Real.rpow_mul (radius_pos _).le,MassTime.radius,← Real.rpow_natCast,
    ← Real.rpow_natCast,← Real.rpow_mul (by positivity),← Real.rpow_mul (by positivity),
    mul_comm (E*q)]

end CriticalTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
