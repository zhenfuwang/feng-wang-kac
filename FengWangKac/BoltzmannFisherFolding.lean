import FengWangKac.BoltzmannFisherSphere

/-! # Folding preserves both extended nonnegative spherical functionals -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Fisher
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {ξ η z y p₁ p₂ q₁ q₂ : Velocity} {e d₀ e' : Direction} {r' Λ U J₀ B₀ K₀ D₀ : ℝ}
variable {x₀ x₁ x₂ : Event} {m₀ : ℕ} {h : Velocity → ℝ}
variable {P P' : Event → ℝ} {q₀ : Pair} {S₀ : Shell} {F₀ : Frame} {x₃ : Spin}
variable {G₀ G₁ G₂ : Velocity →L[ℝ] ℝ} {ι : Type*} [MeasurableSpace ι] {π₀ : Measure ι}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def flipSecond (z : Directions) : Directions := (z.1,-z.2)

theorem flipSecond_preserving : MeasurePreserving flipSecond directions directions :=
  (MeasurePreserving.id surface).prod antipodal

theorem measurable_weight (b : Angular) :
    Measurable (fun z : Directions => ENNReal.ofReal (b (dot z.1 z.2))) :=
  (b.measurable.comp ((continuous_subtype_val.comp continuous_fst).inner (𝕜 := ℝ)
    (continuous_subtype_val.comp continuous_snd)).measurable).ennreal_ofReal

theorem circle_unfold (b : Angular) {P : Directions → ℝ} (hm : Measurable P)
    (he : ∀ z, P (flipSecond z) = P z) : circle (unfolded b) P = circle b P := by
  let H := fun z : Directions => ENNReal.ofReal (b (dot z.1 z.2)) * ENNReal.ofReal (P z)
  have hH : Measurable H := (measurable_weight b).mul hm.ennreal_ofReal
  have hf := flipSecond_preserving.lintegral_comp hH
  calc
    _ = ∫⁻ z, ENNReal.ofReal (1/2) * (H z + H (flipSecond z)) ∂directions := by
      refine lintegral_congr fun z => ?_
      change ENNReal.ofReal (symmetric b _) * _ = _
      unfold H
      rw [he,← add_mul,← mul_assoc]
      congr 1
      rw [show dot (flipSecond z).1 (flipSecond z).2 = -dot z.1 z.2 from dot_flip _ _,
        ← ENNReal.ofReal_add (b.nonneg _) (b.nonneg _),
        ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1/2)]
      congr 1
      unfold symmetric
      ring
    _ = ∫⁻ z, H z ∂directions := by
      rw [lintegral_const_mul _ (show Measurable (fun z => H z + H (flipSecond z)) from
          hH.add (hH.comp flipSecond_preserving.measurable)),
        lintegral_add_left hH,hf,mul_add,← add_mul,
        ← ENNReal.ofReal_add (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2)]
      norm_num
    _ = _ := rfl

theorem SphereGap.fold (hg : SphereGap (unfolded b) Λ) : SphereGap b Λ := by
  intro g hd he
  have hc : Measurable (contrast g) := by
    have hm := hd.continuous.measurable
    unfold contrast mismatch
    fun_prop
  have hi : Measurable (iterated g) := by
    have hm := hd.continuous.measurable
    have ha := (angular_continuous hd).measurable
    unfold iterated
    fun_prop
  have h₁ (z : Directions) : contrast g (flipSecond z) = contrast g z := by
    change mismatch _ (exp (g (-(z.2:Velocity)))) = _
    rw [he]
    rfl
  have h₂ (z : Directions) : iterated g (flipSecond z) = iterated g z := by
    unfold iterated flipSecond
    simp only [angular_even hd he]
    rw [show ((-z.2:Direction):Velocity) = -(z.2:Velocity) from rfl,he]
  simpa only [circle_unfold b hc h₁,circle_unfold b hi h₂] using hg g hd he

end Fisher

end FengWangKac.Boltzmann
