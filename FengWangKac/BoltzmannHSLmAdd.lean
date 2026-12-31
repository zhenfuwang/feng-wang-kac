import FengWangKac.BoltzmannHSLmCompare
import FengWangKac.BoltzmannAngularTilt

/-! # Linear operations on collision angles -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ} {e e' : Direction} {b₁ b₂ b' : Angular}
variable {ν₁ ν₂ D₁ D₂ l₁ l₂ : ℝ} {β₁ β₂ : ℝ → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ}
variable {φ : ℕ → ℕ} {ψ : Velocity → ℝ}



def Adds (b b₁ b' : Angular) (ε : ℝ) : Prop :=
  ∀ x, b' x = b x + ε * b₁ x

private theorem second_sum (b b₁ : Angular) (ε : ℝ) :
    (∫ σ, secondWeight (fun x => b x + ε * b₁ x) (dot pole σ) ∂surface) =
      b.betaTwo + ε * b₁.betaTwo := by
  rw [← b.second_integral pole,← b₁.second_integral pole,← integral_const_mul,
    ← integral_add (b.second_integrable _) ((b₁.second_integrable _).const_mul _)]
  exact integral_congr_ae (ae_of_all _ fun σ => by unfold secondWeight; ring)

def augment (b b₁ : Angular) (hε : 0 ≤ ε) : Angular where
  value x := b x + ε * b₁ x
  measurable := b.measurable.add (measurable_const.mul b₁.measurable)
  nonneg x := add_nonneg (b.nonneg _) (mul_nonneg hε (b₁.nonneg _))
  positive := by
    rw [second_sum]
    exact add_pos_of_pos_of_nonneg b.second_pos (mul_nonneg hε b₁.second_pos.le)

theorem augment_adds (b b₁ : Angular) (hε : 0 ≤ ε) :
    Adds b b₁ (augment b b₁ hε) ε := fun _ => rfl

theorem Adds.second (h : Adds b b₁ b' ε) : b'.betaTwo = b.betaTwo + ε * b₁.betaTwo := by
  rw [Angular.betaTwo,funext h]
  exact second_sum b b₁ ε

theorem Adds.folded (h : Adds b b₁ b' ε) (hb : b.Folded) (hc : b₁.Folded) : b'.Folded := by
  intro x hx
  by_contra hm
  have hi := not_not.mp (mt (@hb x) hm)
  have hj := not_not.mp (mt (@hc x) hm)
  exact hx (by rw [h x,hi,hj,mul_zero,add_zero])

theorem Adds.unfold (h : Adds b b₁ b' ε) :
    Adds (unfolded b) (unfolded b₁) (unfolded b') ε := by
  intro x
  change symmetric b' x = symmetric b x + ε * symmetric b₁ x
  rw [symmetric,symmetric,symmetric,h x,h (-x)]
  ring

theorem Adds.integral (h : Adds b b₁ b' ε) (hε : 0 ≤ ε)
    {H : Fisher.Directions → ℝ} (hH : Measurable H) :
    Fisher.circle b' H = Fisher.circle b H + ENNReal.ofReal ε * Fisher.circle b₁ H := by
  have hi (b : Angular) := (Fisher.measurable_weight b).mul hH.ennreal_ofReal
  unfold Fisher.circle
  rw [← lintegral_const_mul _ (hi b₁),← lintegral_add_left (hi b)]
  refine lintegral_congr fun z => ?_
  dsimp only
  rw [h _,ENNReal.ofReal_add (b.nonneg _) (mul_nonneg hε (b₁.nonneg _)),
    ENNReal.ofReal_mul hε,add_mul,mul_assoc]

theorem Adds.angle (h : Adds b b₁ b' ε) (hε : 0 ≤ ε) :
    angleMeasure b' = angleMeasure b + ENNReal.ofReal ε • angleMeasure b₁ := by
  unfold angleMeasure
  have hi (b : Angular) : Measurable (fun θ => ENNReal.ofReal (b (cos θ))) :=
    (b.measurable.comp measurable_cos).ennreal_ofReal
  rw [← withDensity_smul _ (hi b₁),← withDensity_add_left (hi b)]
  congr 1
  funext s
  dsimp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul]
  rw [h _,ENNReal.ofReal_add (b.nonneg _) (mul_nonneg hε (b₁.nonneg _)),ENNReal.ofReal_mul hε]

end Continuation.Viscosity
end FengWangKac.Boltzmann
