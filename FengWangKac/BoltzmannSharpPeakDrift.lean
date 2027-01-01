import FengWangKac.BoltzmannSharpPeakTrade

/-! # Peak drift at both endpoint exponents -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Partial
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P Q N G Z V σ d₀ p q τ₀ η₀ : ℝ}
namespace SharpPeak
open Fisher.LocalCap Nested.Endpoint.Polynomial
open Viscosity
variable {I J W E U₀ H₀ D₀ R₀ t t₀ t₁ α₀ p₀ q₀ γ₃ Λ : ℝ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f} {i m₀ : ℕ}

private theorem combine {F H G D E S W I : ℝ} (hM : 0 < M) (hD : 0 < D)
    (hY : 0 < Y)
    (hf : 2*F ≤ 4*(M*L)*Y + D*M*G - D*M*S)
    (hl : L ≤ H*I + E*J*M^p)
    (hg : G ≤ W*J*M^p)
    (hs : 4*Y*H*I + 2*M^q ≤ D*S) :
    F ≤ ((4*Y*E+D*W)/2)*J*M^(1+p) - M^(1+q) := by
  rw [Real.rpow_add hM, Real.rpow_add hM,Real.rpow_one]
  linarith only [hf,mul_le_mul_of_nonneg_left hl (mul_pos hM hY).le,
    mul_le_mul_of_nonneg_left hg (mul_pos hD hM).le,mul_le_mul_of_nonneg_left hs hM.le]

/-- The same exponents work at every peak, without a cutoff on its location.
The polynomial order of the potential is chosen before its bound. -/
theorem drift (H : Law γ₀ ν₀ σ k) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hY : 0 < Y) (K B : ℝ) :
    ∃ i : ℕ, ∀ R₀ > (0:ℝ), ∃ G > (0:ℝ),
    ∀ ⦃b' : Angular⦄ ⦃γ c C a A L J : ℝ⦄ ⦃f : Velocity → ℝ⦄,
      Dominates b b' Y → VerySoft γ → γ₀ ≤ γ →
      LogSlice f c C a A L → Expected volume (Relaxation.weight 2 f) K →
      Expected volume (fun w => f w^3) B → 1 ≤ J →
      ∀ v, (∀ w, f w ≤ f v) → 1 ≤ f v →
      Expected volume (Nested.Endpoint.Polynomial.potential i f v (2+ν₀)) (R₀*J) →
      softQ b' γ f v ≤ G*J*(f v)^(1+σ*k) - (f v)^(1+ν₀*k) := by
  obtain ⟨R,U₀,h⟩ := cuts K B
  let W := 4*Y*Morrey.price γ₀ + 2
  have hw : 0 < W := by
    have := Morrey.price_nonneg γ₀
    unfold W
    positivity
  obtain ⟨U,j,F,hc⟩ := Band.choose H.angle (drain_pos h.radius hb.lower_pos ν₀) R W
  refine ⟨j*3,fun R₀ hR => ?_⟩
  let P := 2^(j*3)*R₀
  have hP : 0 < P := by unfold P; positivity
  have he := lossCost_pos H.positive hP ν₀
  have hu := fee_pos h.radius F.pos hP
  refine ⟨(4*Y*lossCost ν₀ σ P+W*fee R U P)/2,by positivity,?_⟩
  intro b' γ c C a A L J f ho hγ hh hf hk hB hJ v hm hv hpot
  have hp := hf.density.pos v
  have ha := H.angle
  obtain ⟨h₁,h₂⟩ := mass_pair hf.density hf.continuous hpot (by positivity)
  simp only [← mul_assoc (2^(j*3) : ℝ) R₀ J] at h₁ h₂
  exact combine hp hw hY
    (trade H F h hb ho hγ hf hm hk hB hP (zero_le_one.trans hJ) hv h₂ hw hc)
    (H.frequency_bound hγ hh hf.density hf.continuous hm hv hP hJ h₁)
    le_rfl (by unfold W; exact le_of_eq (by ring))

end SharpPeak
end FengWangKac.Boltzmann.Continuation.Partial
