import FengWangKac.BoltzmannBackwardScale

/-! # Uniform improvement of small ball masses up to a prescribed height -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation.Backward
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α m r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n} {Z : ∀ n, ℝ → State n}
variable {seq : ℕ → Velocity → ℝ} {ι : Type*} {φ : ℕ → ℕ} {h : Velocity → ℝ}
open Viscosity Partial Partial.Smoothing
variable {P : Scheme b γ f} {times : ℕ → ℝ}
open Appendix Relaxation
variable {ξ y z : Velocity} {η κ ρ ν δ₀ U h₀ τ₀ : ℝ} {γ₀ γ₁ : ℝ}
variable {p₀ p₁ p₂ j₀ k₀ z₀ z₁ σ₀ h₁ s₀ N : ℝ}

theorem height_mass (hf : PositiveDensity g) (hM : 0 < M) (hu : ∀ v, g v ≤ 3*M)
    (ξ : Velocity) (hr : 0 < r) :
    Morrey.mass ξ r g ≤ (exp 1 * (3*Packets.radialMass 0)) * (M*r^3) := by
  have h := average_bound hr hf.integrable (by positivity : 0 ≤ 3*M) (ae_of_all _ hu) ξ
  exact ((mass_le hf hr le_rfl ξ).trans
    (mul_le_mul_of_nonneg_left h (exp_pos _).le)).trans_eq (by ring)

theorem interpolate (H : Scales κ δ m p₀ j₀ z₀ z₁) (hδ : 0 < δ)
    (hK : 0 < K) (hM : 1 ≤ M) (ht : T-t ≤ M^(-p₀))
    (hf : PositiveDensity g) (hu : ∀ v, g v ≤ 3*M)
    (hb : ∀ (ξ : Velocity) (r ρ : ℝ), 0 < r → T-t ≤ r^δ → ρ ≤ r →
      Morrey.mass ξ ρ g ≤ K*r^m) (ξ : Velocity) (hr : 0 < r) (hr' : r ≤ 1) :
    Morrey.mass ξ r g ≤ max (exp 1 * (3*Packets.radialMass 0)) K * r^j₀ := by
  have hM' := zero_lt_one.trans_le hM
  have hn := Packets.radialMass_nonneg 0
  rcases le_total r (M^(-z₀)) with hd|hd
  · exact (height_mass hf hM' hu ξ hr).trans (mul_le_mul (le_max_left _ _)
      (H.small_bound hM hr hd) (by positivity) (by positivity))
  have ht' := ht.trans_eq (H.duration hM)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ K)
    (by positivity : 0 ≤ r^j₀))
  rcases le_total r (M^(-z₁)) with hz|hz
  · exact (hb ξ _ _ (by positivity) ht' hz).trans
      (mul_le_mul_of_nonneg_left (H.intermediate_bound hM hd) hK.le)
  have hl := ht'.trans (rpow_le_rpow (by positivity) hz hδ.le)
  exact (hb ξ _ _ hr hl le_rfl).trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_ge hr hr' H.coarse) hK.le)

theorem uniform_mass (hP : P.Limit φ u) (hb : PowerAngles b β ν₀ θ l D)
    (hd : -2-γ < δ) (hu : δ ≤ 1) (ha : ν₀ < δ) (hT : Growth (u T) m)
    (H : Scales κ δ m p₀ j₀ z₀ z₁) :
    ∃ K > (0:ℝ), ∀ {M t : ℝ} {g : Velocity → ℝ}, 1 ≤ M → 0 ≤ t → t ≤ T →
      T-t ≤ M^(-p₀) → PositiveDensity g → u t =ᵐ[volume] g → (∀ v, g v ≤ 3*M) →
      ∀ (ξ : Velocity) (r : ℝ), 0 < r → r ≤ 1 → Morrey.mass ξ r g ≤ K*r^j₀ := by
  obtain ⟨K,hK,h⟩ := past_growth hP hb hd hu ha hT
  have hδ := hb.exponent.1.trans ha
  refine ⟨max (exp 1 * (3*Packets.radialMass 0)) K,lt_max_of_lt_right hK,?_⟩
  intro M t g hM ht ht' hh hg he h₀ ξ r hr hr'
  exact interpolate H hδ hK hM hh hg h₀ (h ht ht' hg he) ξ hr hr'

end Continuation.Backward
end FengWangKac.Boltzmann
