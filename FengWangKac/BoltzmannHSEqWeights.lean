import FengWangKac.BoltzmannHSEqBand

/-! # Uniform angular comparison for vanishing viscosity -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Partial
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P Q N G Z V σ d₀ p q τ₀ η₀ : ℝ}
open Fisher.LocalCap

open Appendix.Regularized Decay
variable {c₀ A₀ Λ : ℝ}
open Viscosity Appendix.ClassicalUpgrade
open Appendix.ClassicalUpgrade.HigherOrder
namespace Smoothing

variable {ν₁ μ α₀ Λ₀ W H : ℝ} {β₁ : ℝ → ℝ}
variable {F : ℝ → ℝ}

theorem compare_integral (S : Scheme b γ f) (hf : Integrable F (angleMeasure b))
    (hg : Integrable F (angleMeasure (S.law 0))) (hn : ∀ s, FoldAngle s → 0 ≤ F s) (n : ℕ) :
    Integrable F (angleMeasure (S.law n)) ∧
    (∫ s, F s ∂angleMeasure (S.law n)) ≤
      (∫ s, F s ∂angleMeasure b) +
        S.coefficient n / S.coefficient 0 * ∫ s, F s ∂angleMeasure (S.law 0) := by
  have he := (S.range 0).1
  have ht := (S.range n).1
  have h₀ : Integrable F (angleMeasure S.extra) := by
    rw [(S.adds 0).angle he.le,integrable_add_measure,
      integrable_smul_measure (ENNReal.ofReal_ne_zero_iff.mpr he) ENNReal.ofReal_ne_top] at hg
    exact hg.2
  have hp : 0 ≤ ∫ s, F s ∂angleMeasure b :=
    integral_nonneg_of_ae ((angleMeasure_range S.base.folded).mono hn)
  rw [(S.adds n).angle ht.le,(S.adds 0).angle he.le]
  have hi (m : ℕ) := h₀.smul_measure (ENNReal.ofReal_ne_top (r := S.coefficient m))
  refine ⟨hf.add_measure (hi _),?_⟩
  rw [integral_add_measure hf (hi _),integral_add_measure hf (hi _),
    integral_smul_measure,integral_smul_measure,smul_eq_mul,smul_eq_mul,
    ENNReal.toReal_ofReal he.le,ENNReal.toReal_ofReal ht.le]
  refine add_le_add le_rfl ?_
  rw [div_mul_eq_mul_div,le_div_iff₀ he]
  linarith only [mul_nonneg ht.le hp]

theorem compare_strip (S : Scheme b γ f)
    (hZ : 1 ≤ Z) (hh : h ∈ Ioc (0:ℝ) 1) (hw : 2*width d Z h ≤ π/2) (n : ℕ) :
    stripMass b d Z h ≤ stripMass (S.law n) d Z h ∧
      S.coefficient n * stripMass (S.law 0) d Z h ≤ stripMass (S.law n) d Z h := by
  obtain ⟨_,_,_,_,hb,_⟩ := S.angular n
  have hm := strip_finite hb (zero_lt_one.trans_le hZ) hh.1 hw
  have he := (S.range n).1
  have hi : ENNReal.ofReal (S.coefficient n) • angleMeasure (S.law 0) ≤
      angleMeasure (S.law n) := by
    unfold angleMeasure
    have hf : Measurable (fun θ => ENNReal.ofReal (S.law 0 (cos θ))) :=
      ((S.law 0).measurable.comp measurable_cos).ennreal_ofReal
    rw [← withDensity_smul _ hf]
    refine withDensity_mono (ae_of_all _ fun x => ?_)
    rw [Pi.smul_apply,smul_eq_mul,← ENNReal.ofReal_mul he.le]
    apply ENNReal.ofReal_le_ofReal
    rw [S.adds n _,S.adds 0 _,mul_add]
    exact add_le_add (mul_le_of_le_one_left (b.nonneg _) (S.range n).2)
      (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (S.extra.nonneg _) (S.range 0).2) he.le)
  have hu : angleMeasure b ≤ angleMeasure (S.law n) := by
    rw [(S.adds n).angle he.le]
    exact fun _ => le_add_right le_rfl
  have hj := ENNReal.toReal_mono hm (hi (band (width d Z h)))
  rw [Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal he.le] at hj
  exact ⟨ENNReal.toReal_mono hm (hu _),hj⟩

theorem uniform_window (S : Scheme b γ f) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hν : ν₀ < 1) :
    ∃ d, Margin d ∧ 18*d ≤ 3+γ ∧ ∃ W, ∀ n, Window (S.law n) d W := by
  obtain ⟨_,_,_,_,hp,hu⟩ := S.angular 0
  obtain ⟨d,hd,hd',hg⟩ := Admits.exists_pair ⟨hb.exponent.1,hν⟩ ⟨hp.exponent.1,hu⟩ S.soft
  obtain ⟨P,hP⟩ := window hb hd
  obtain ⟨Q,hQ⟩ := window hp hd'
  have he := (S.range 0).1
  have h₁ := hP.positive
  have h₂ := hQ.positive
  let W := P + Q / S.coefficient 0
  have hw : P ≤ W := le_add_of_nonneg_right (by positivity)
  refine ⟨d,hd.toMargin,hg,W,fun n => ?_⟩
  have ht := (S.range n).1
  have h₀ := compare_integral S hP.small hQ.small (fun _ hs => tariff_nonneg d hs) n
  obtain ⟨_,_,_,_,hk,_⟩ := S.angular n
  refine ⟨h₁.trans_le hw,h₀.1,h₀.2.trans ?_,fun hZ hh hi =>
    strip_finite hk (zero_lt_one.trans_le hZ) hh.1 hi,?_,?_,?_⟩
  · unfold W
    rw [div_mul_eq_mul_div]
    exact add_le_add hP.cost (div_le_div_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hQ.cost ht.le).trans
        (mul_le_of_le_one_left h₂.le (S.range n).2)) he.le)
  · intro Z h hZ hh hi
    have hx : 0 ≤ stripMass b d Z h := measureReal_nonneg
    have hy := hh.1
    exact (hP.spread hZ hh hi).trans (mul_le_mul
      (mul_le_mul_of_nonneg_right hw (by positivity)) (compare_strip S hZ hh hi n).1 hx
      (mul_nonneg (h₁.le.trans hw) (by positivity)))
  · intro Z hZ
    exact (compare_integral S (hP.bounded hZ) (hQ.bounded hZ)
      (fun _ hs => (pulse_range (zero_lt_one.trans_le hZ) hs d).1.le) n).1
  intro Z h hZ hh hi
  have hz := zero_lt_one.trans_le hZ
  have hy := hh.1
  have h₃ := compare_integral S (hP.bounded hZ) (hQ.bounded hZ)
    (fun _ hs => (pulse_range hz hs d).1.le) n
  obtain ⟨h₄,h₅⟩ := compare_strip S hZ hh hi n
  refine h₃.2.trans ((add_le_add (hP.compare hZ hh hi)
    (mul_le_mul_of_nonneg_left (hQ.compare hZ hh hi) (by positivity))).trans ?_)
  have hu₁ := mul_le_mul_of_nonneg_left h₄ (by positivity : 0 ≤ P*Z^d*h^(4*d^2))
  have hu₂ := mul_le_mul_of_nonneg_left h₅
    (by positivity : 0 ≤ (Q / S.coefficient 0)*Z^d*h^(4*d^2))
  unfold W
  simp only [div_eq_mul_inv] at hu₂ ⊢
  linarith only [hu₁,hu₂]


end Smoothing

end FengWangKac.Boltzmann.Continuation.Partial
