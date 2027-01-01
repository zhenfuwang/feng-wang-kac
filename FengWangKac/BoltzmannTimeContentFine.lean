import FengWangKac.BoltzmannTimeContentCompact
import FengWangKac.BoltzmannScaleSumSingular
import FengWangKac.BoltzmannTailRegularityLate

/-! # Vanishing covering costs at the critical exponent with divergent discounts -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal Topology

namespace FengWangKac.Boltzmann.Continuation.Viscosity
namespace TimeContent

variable {E : Set ℝ} {P R W : ℕ → ℝ} {a b x y s t r d ε : ℝ}
variable {F : Finset (ℕ × ℝ)} {n i : ℕ}

open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Partial
open MassTime (radius_pos)
local notation "dy" => MassTime.radius
variable {γ ν₀ l D H C A L Λ : ℝ} {β : ℝ → ℝ} {b₀ : Angular}
variable {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ} {φ : ℕ → ℕ} {S : Scheme b₀ γ f}

/-- As fine as desired, including the extra factor reciprocal to W. -/
def Fine (E : Set ℝ) (ν₀ σ : ℝ) (W : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, ∀ ε > (0:ℝ), ∃ F : Finset (ℕ × ℝ),
    Covers E (fun i => dy (n+i)^ν₀) F ∧
    (∑ z ∈ F, dy (n+z.1)^σ / W (n+z.1)) < ε

theorem fine (hl : S.Limit φ u) (hb : PowerAngles b₀ β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (hW : ∀ i, 0 < W i) (ha : Antitone W)
    (hd : ¬ Summable W) : Fine (singular u) ν₀ (-2-γ-ν₀) W := by
  intro n ε hε
  let σ := -2-γ-ν₀
  let R : ℕ → ℝ := fun i => dy (n+i)^ν₀
  let P : ℕ → ℝ := fun i => dy (n+i)^σ / W (n+i)
  have h : Data (singular u) R P := ⟨TailRegularity.compact hl hb hc.le,
    fun i => Real.rpow_pos_of_pos (radius_pos _) _,fun i =>
      div_nonneg (Real.rpow_nonneg (radius_pos _).le _) (hW _).le⟩
  refine h.cheap (fun μ hμ hI => ?_) hε
  let W' := fun i => W (n+i)
  have hm : Antitone W' := fun _ _ h => ha (Nat.add_le_add_left h n)
  have hu : ¬ Summable W' := by
    intro hh
    apply hd
    exact (summable_nat_add_iff n).mp (by simpa only [W',Nat.add_comm n] using hh)
  refine ScaleSum.singular_null (C := dy n^σ) hl hb hc
    (Real.rpow_pos_of_pos (radius_pos n) ν₀) (fun i => hW (n+i)) hm hu ?_
  intro i t
  have he := (le_div_iff₀' (hW (n+i))).mp (hI i t)
  unfold R at he
  rw [Accumulated.shift,Real.mul_rpow (radius_pos _).le (radius_pos _).le,
    Real.mul_rpow (radius_pos _).le (radius_pos _).le] at he
  exact he

end TimeContent
end FengWangKac.Boltzmann.Continuation.Viscosity
