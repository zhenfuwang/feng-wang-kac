import FengWangKac.BoltzmannMassTimeInitial

/-! # Iterating the power estimate through sparse exceptions -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace MassTime
open RightPeak CapMass LocalMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ₀ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
open Partial Comparison
variable {b' : Angular} {γ₂ τ₁ Y₀ Z₀ j₀ : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {F₁ G₁ : Ω → ℝ}
variable {p₁ p₂ α₁ θ₁ J₁ K₁ M₁ q₁ h δ₁ z₁ z₂ : ℝ} {Z₁ : ℝ → ℝ}
variable {χ η₁ a₁ ℓ z₀' X₁ J₂ θ₂ ι₁ ι₂ P₁ : ℝ} {ξ₁ : Velocity}
open Partial.Smoothing
variable {P₂ : RightPeak.Powers γ ν₀ A}
variable {P₃ : ℕ → ℝ} {d₂ b₁ V W₁ E Q Y₁ K₂ L₀ L₁ : ℝ}

def factorAt (P : ℕ → ℝ) (n : ℕ) := (2:ℝ)^(∑ i ∈ Finset.range n, P i)

theorem factorAt_one (hp : ∀ n, 0 ≤ P₃ n) (n : ℕ) : 1 ≤ factorAt P₃ n :=
  Real.one_le_rpow (by norm_num) (Finset.sum_nonneg fun _ _ => hp _)

theorem factorAt_succ (P : ℕ → ℝ) (n : ℕ) :
    factorAt P (n+1) = 2^(P n) * factorAt P n := by
  unfold factorAt
  rw [Finset.sum_range_succ,Real.rpow_add (by norm_num : (0:ℝ) < 2),mul_comm]

theorem iterate_local (hl : S.Limit φ u) (hf : ∀ y ≥ 0, PositiveDensity (u y))
    (hb : PowerAngles b β ν₀ (π/2) l D) (P₂ : RightPeak.Powers γ ν₀ A)
    (hs : 0 ≤ s) (hT : s < T) (hM : 0 < M) (hb' : b₁ < P₂.q)
    (hp : ∀ n, 0 ≤ P₃ n)
    (hc : ∀ n, s+span P₂ (radius n) ≤ T →
      3 ≤ P₃ n ∨ Budget u A b₁ s (s+span P₂ (radius n)) (radius (n+1)) M) :
    ∃ K ≥ (1:ℝ), ∀ n, Bound u P₂ s (radius n) (factorAt P₃ n * K) := by
  obtain ⟨r₀,hr₀,hstep⟩ := MassTime.step_local hl hf hb P₂ hs (hs.trans hT.le) hM hb'
  obtain ⟨n₀,hn⟩ := choose_scale P₂ hT hr₀
  obtain ⟨K,hK,hinit⟩ := start hl hs P₂ n₀
  have hk := one_pos.trans_le hK
  have hle (i : ℕ) := le_mul_of_one_le_left hk.le (factorAt_one hp i)
  refine ⟨K,hK,fun n => ?_⟩
  induction n with
  | zero => exact (hinit _ (Nat.zero_le _)).mono (hle _)
  | succ n ih =>
    rcases le_or_gt n₀ n with hi|hi
    · have h₁ := hK.trans (hle n)
      have h₂ := mul_pos (one_pos.trans_le (factorAt_one hp n)) hk
      have hr := radius_pos (n+1)
      have h₃ : Bound u P₂ s (2*radius (n+1)) (factorAt P₃ n*K) := by
        rwa [twice]
      rw [factorAt_succ,mul_assoc]
      rcases hc n (hn n hi).2 with hd|hd
      · refine (h₃.next hl hs hr h₁).mono (mul_le_mul_of_nonneg_right ?_ h₂.le)
        exact le_trans (by norm_num : (8:ℝ) ≤ (2:ℝ)^(3:ℝ))
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) hd)
      exact (hstep _ hr (by rw [twice]; exact (hn n hi).1)
        (by rw [twice]; exact (hn n hi).2) (by rwa [twice]) _ h₁ h₃).mono
        (le_mul_of_one_le_left h₂.le (Real.one_le_rpow (by norm_num) (hp n)))
    exact (hinit _ hi).mono (hle _)

theorem iterate (hl : S.Limit φ u) (hf : ∀ y ≥ 0, PositiveDensity (u y))
    (hb : PowerAngles b β ν₀ (π/2) l D) (P₂ : RightPeak.Powers γ ν₀ A)
    (hs : 0 ≤ s) (hT : s < T) (hM : 0 < M) (hb' : b₁ < P₂.q)
    (hp : ∀ n, 0 ≤ P₃ n)
    (hc : ∀ n, 3 ≤ P₃ n ∨ Budget u A b₁ s T (radius (n+1)) M) :
    ∃ K ≥ (1:ℝ), ∀ n, Bound u P₂ s (radius n) (factorAt P₃ n * K) := by
  refine iterate_local hl hf hb P₂ hs hT hM hb' hp (fun n ht => ?_)
  exact (hc n).imp_right fun h R hR τ H X hτ hh hu => h R hR τ H X hτ hh (hu.trans ht)

end MassTime
end FengWangKac.Boltzmann.Continuation.Viscosity
