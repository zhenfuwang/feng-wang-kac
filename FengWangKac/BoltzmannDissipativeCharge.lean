import FengWangKac.BoltzmannDissipativeProbe

/-! # A reversible quadratic charge for selected collisions -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation.Fluctuation.Dissipative
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α m r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n} {Z : ∀ n, ℝ → State n}
variable {seq : ℕ → Velocity → ℝ} {ι : Type*} {φ : ℕ → ℕ} {h : Velocity → ℝ}
open Viscosity
variable {P : Scheme b γ f} {times : ℕ → ℝ}
open Appendix
open Sharp.Rosenthal Restart
variable {ξ y z : Velocity} {η κ ρ ν δ₀ U h₀ τ₀ : ℝ} {γ₀ γ₁ : ℝ}
variable {Z₀ : ℝ → ℝ}
variable {p₀ p₁ p₂ j₀ k₀ z₀ z₁ σ₀ h₁ s₀ N : ℝ}
variable {size : ℕ → ℕ} {m₀ j₁ k₁ : ℕ} {J : ℝ → ℝ} {probeSeq : ℕ → ℝ → ℝ}
variable {defect : ℕ → ℕ → ℝ}
variable {z y₀ z₀' x₀' : State n} {W' : Rate} {i₀ : ℕ}
variable {ℓ : Filter ι} [ℓ.IsCountablyGenerated] {U₀ : ι → State n}
variable {D₀ H : Event → ℝ} {G₀ : Pair → ℝ} {e : Event} {Y₀ : Attempt n}

/-- Pairing both orientations allows the linear difference to be replaced
by a quadratic error. This operation can be restricted to selected speeds. -/
def quadratic (a b : ℝ) := (b-a)^2 / (2*(a+b))

theorem quadratic_symm (a b : ℝ) : quadratic a b = quadratic b a := by
  rw [quadratic,quadratic,add_comm a b,← neg_sub b a,neg_sq]

theorem quadratic_bound (ha : 0 < a) (hb : 0 < B) :
    |quadratic a B| ≤ |B-a| := by
  unfold quadratic
  rw [abs_of_nonneg (by positivity),div_le_iff₀ (by positivity)]
  have hh : |B-a| ≤ 2*(a+B) := abs_le.mpr ⟨by linarith,by linarith⟩
  simpa only [← sq,sq_abs] using mul_le_mul_of_nonneg_left hh (abs_nonneg (B-a))

theorem quadratic_test (ha : 0 < a) (hb : 0 < B) (x y : ℝ) :
    2 * (a*x*(y-x) + B*y*(x-y)) ≤
      quadratic a B * x^2 + quadratic B a * y^2 := by
  rw [quadratic_symm B a,← mul_add,quadratic,div_mul_eq_mul_div,
    le_div_iff₀ (by positivity)]
  linarith only [sq_nonneg (2*(a+B)*(x-y)-(B-a)*(x+y)),sq_nonneg ((B-a)*(x-y))]

theorem linear_test (ha : 0 < a) (hb : 0 < B) (x y : ℝ) :
    2 * (a*x*(y-x) + B*y*(x-y)) ≤ (B-a)*x^2 + (a-B)*y^2 := by
  linarith only [mul_nonneg (add_pos ha hb).le (sq_nonneg (x-y))]

def incoming (g : Velocity → ℝ) (e : Event) := product g g (before e)

structure Charge (g : Velocity → ℝ) (D₀ : Event → ℝ) : Prop where
  measurable : Measurable D₀
  dominated : ∀ e, |D₀ e| ≤ |Viscosity.difference g e|
  inequality : ∀ e x y, 2 * (incoming g e * x * (y-x) +
    incoming g (reversal e) * y * (x-y)) ≤ D₀ e * x^2 + D₀ (reversal e) * y^2

def adjust (g : Velocity → ℝ) (S : Set Event) (e : Event) :=
  by
    classical
    exact if e ∈ S then quadratic (incoming g e) (incoming g (reversal e))
      else Viscosity.difference g e

theorem adjust_charge (hg : PositiveDensity g) (hm : Measurable g) {E : Set Event}
    (he : MeasurableSet E) (hr : ∀ e, reversal e ∈ E ↔ e ∈ E) :
    Charge g (adjust g E) := by
  have hi : Measurable (incoming g) :=
    (hm.comp measurable_fst.fst).mul (hm.comp measurable_fst.snd)
  have hd (e) : Viscosity.difference g e = incoming g (reversal e) - incoming g e := by
    rw [incoming,before_reverse]
    rfl
  have hp (e) : 0 < incoming g e := mul_pos (hg.pos _) (hg.pos _)
  constructor
  · have hj := hi.comp reversal.measurable
    refine Measurable.ite he ?_ (Viscosity.difference_meas hm)
    exact ((hj.sub hi).pow_const 2).div (measurable_const.mul (hi.add hj))
  · intro e
    unfold adjust
    split
    · rw [hd]
      exact quadratic_bound (hp e) (hp _)
    exact le_rfl
  intro e x y
  have hu : reversal (reversal e) = e := reverse_reverse e
  by_cases h : e ∈ E
  · simp only [adjust,if_pos h,if_pos ((hr e).mpr h),hu]
    exact quadratic_test (hp e) (hp _) x y
  simp only [adjust,if_neg h,if_neg (mt (hr e).mp h),hd,hu]
  exact linear_test (hp e) (hp _) x y

end Continuation.Fluctuation.Dissipative
end FengWangKac.Boltzmann
