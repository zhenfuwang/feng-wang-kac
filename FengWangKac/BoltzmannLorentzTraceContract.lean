import FengWangKac.BoltzmannLorentzTraceSequence

/-! # Absorbing shifted sums at the critical exponent -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LorentzTrace
open CriticalTrace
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

open MassTime (radius_pos radius_one twice)
variable {F₂ : Velocity → ℝ} {Y₂ U₂ V₂ L₂ : ℕ → ℝ} {R₂ C₂ H₂ A₂ : ℝ}
variable {W₂ : ℕ → ℝ} {N₂ : ℕ}

theorem bounded_sum (hu : ∀ i, 0 ≤ U₂ i) (hv : ∀ i, 0 ≤ V₂ i)
    (hh : ∀ i, U₂ i ≤ V₂ i + (1/2)*U₂ (i+1))
    (hm : ∀ i, U₂ i ≤ M) (hs : Summable V₂) : Summable U₂ := by
  refine summable_of_sum_range_le hu (c := 2*(∑' i, V₂ i)+M) (fun N => ?_)
  have he := Finset.sum_le_sum (s := Finset.range N) (fun i _ => hh i)
  rw [Finset.sum_add_distrib,← Finset.mul_sum] at he
  have hi : (∑ i ∈ Finset.range N, U₂ (i+1)) + U₂ 0 =
      (∑ i ∈ Finset.range N, U₂ i) + U₂ N := by
    rw [← Finset.sum_range_succ,Finset.sum_range_succ']
  linarith only [hi,he,hu 0,hm N,hs.sum_le_tsum (Finset.range N) (fun i _ => hv i)]

theorem recursion (hu : ∀ i, 0 ≤ U₂ i) (hv : ∀ i, 0 ≤ V₂ i)
    (hk : 2 ≤ κ) (hq : 1 ≤ q)
    (hh : ∀ i, U₂ i ≤ V₂ i + (2:ℝ)^(-κ)*U₂ (i+1))
    (hm : ∀ i, U₂ i ≤ M) (hs : Summable (fun i => V₂ i ^ q)) :
    Summable (fun i => U₂ i ^ q) := by
  refine bounded_sum (fun i => Real.rpow_nonneg (hu i) _)
    (V₂ := fun i => 2^q*V₂ i ^q) (fun i => mul_nonneg (by positivity)
      (Real.rpow_nonneg (hv i) q)) (fun i => ?_)
    (M := M^q) (fun i => Real.rpow_le_rpow (hu i) (hm i) (one_pos.trans_le hq).le)
    (hs.mul_left _)
  exact (Real.rpow_le_rpow (hu i) (hh i) (one_pos.trans_le hq).le).trans
    (contract (hv i) (hu _) hk hq)

theorem add_power (hu : ∀ i, 0 ≤ U₂ i) (hv : ∀ i, 0 ≤ V₂ i)
    (hq : 0 < q) (hs : Summable (fun i => U₂ i ^ q))
    (hs' : Summable (fun i => V₂ i ^ q)) :
    Summable (fun i => (U₂ i + V₂ i)^q) := by
  refine Summable.of_nonneg_of_le (fun i => Real.rpow_nonneg (add_nonneg (hu i) (hv i)) _)
    (fun i => ?_) ((hs.mul_left ((2:ℝ)^q)).add (hs'.mul_left ((2:ℝ)^q)))
  simpa only [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (hu i),
    Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (hv i)] using rpow_add (hu i) (hv i) hq

end LorentzTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
