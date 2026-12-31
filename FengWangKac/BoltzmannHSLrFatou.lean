import FengWangKac.BoltzmannHSLrOrbit

/-! # Absolute angular bounds persist at every angle and every time -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Viscosity
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory LongTime Appendix
open Sharp.Sobolev

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ} {e e' : Direction} {b₁ b₂ b' : Angular}
variable {ν₁ ν₂ D₁ D₂ l₁ l₂ : ℝ} {β₁ β₂ : ℝ → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ}
variable {q : ℝ → Velocity → ℝ} {γ' : ℝ}
variable {G J H : Velocity → Velocity} {Gs : ℕ → Velocity → Velocity}
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable {μ : Measure Ω} {μ' : Measure Ω'}
variable {V W : Ω → Velocity} {Vs Ws : ℕ → Ω → Velocity}
variable {𝒰 : Ultrafilter ℕ}

variable {φ : ℕ → ℕ} {ψ : Velocity → ℝ}


open Appendix.Regularized

variable {W₀ : Rate} {F F' : Event → ℝ} {X₀ : Spin}
variable {V₀ : Event} {M₀ : ℝ≥0∞}


theorem extended_expected {a : Ω → ℝ} (ha : ∀ x, 0 ≤ a x) (hk : Expected μ a K) :
    (∫⁻ x, ENNReal.ofReal (a x) ∂μ) ≤ ENNReal.ofReal K := by
  rw [← ofReal_integral_eq_lintegral_ofReal hk.integrable (ae_of_all _ ha)]
  exact ENNReal.ofReal_le_ofReal hk.le

theorem expected_extended {a : Ω → ℝ} (hm : Measurable a) (ha : ∀ x, 0 ≤ a x)
    (hK : 0 ≤ K) (hk : (∫⁻ x, ENNReal.ofReal (a x) ∂μ) ≤ ENNReal.ofReal K) :
    Expected μ a K := by
  have hi : Integrable a μ := ⟨hm.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ ha)).mpr (hk.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ ha),
    ENNReal.ofReal_le_ofReal_iff hK] at hk
  exact ⟨hi,hk⟩

theorem Varying.expect {a : Ω → ℝ} {A : ℕ → Ω → ℝ} (h : Varying μ A a)
    (ha : ∀ x, 0 ≤ a x) (hA : ∀ n x, 0 ≤ A n x) (hk : ∀ n, Expected μ (A n) K) :
    Expected μ a K := by
  have hn : 0 ≤ K := (integral_nonneg (μ := μ) (hA 0)).trans (hk 0).le
  refine expected_extended h.limit ha hn ?_
  refine le_trans ?_ ((lintegral_liminf_le' (μ := μ) (fun n =>
    (h.measurable n).ennreal_ofReal.aemeasurable)).trans
    (liminf_le_of_frequently_le (Eventually.of_forall
      (fun n => extended_expected (hA n) (hk n))).frequently))
  apply lintegral_mono_ae
  filter_upwards [h.tends] with x hx
  exact ((ENNReal.continuous_ofReal.tendsto _).comp hx).liminf_eq.ge

theorem Varying.orbital (h : Varying volume seq f) (γ s : ℝ) :
    Varying ((spinLaw γ).prod volume) (fun n => orbitChange s (seq n)) (orbitChange s f) := by
  have hv : Varying volume (fun n => product (seq n) (seq n)) (product f f) :=
    (h.compose Measure.quasiMeasurePreserving_fst).mul
      (h.compose Measure.quasiMeasurePreserving_snd)
  have hq : radialPairs γ ≪ volume := withDensity_absolutelyContinuous _ _
  have hp : Varying (radialPairs γ) (fun n => product (seq n) (seq n)) (product f f) :=
    ⟨hv.measurable,hv.limit,hq.ae_le hv.tends⟩
  have hw (s : ℝ) := hp.compose (orbit_preserving γ s).quasiMeasurePreserving
  refine ⟨fun n => ((hw s).measurable n).sub ((hw 0).measurable n),
    (hw s).limit.sub (hw 0).limit,?_⟩
  filter_upwards [(hw s).tends,(hw 0).tends] with z hz hz'
  exact hz.sub hz'

theorem Varying.abs_test {a : Ω → ℝ} {A : ℕ → Ω → ℝ} (h : Varying μ A a)
    {g : Ω → ℝ} (hg : Measurable g) :
    Varying μ (fun n x => |A n x| * g x) (fun x => |a x| * g x) := by
  refine ⟨fun n => (h.measurable n).abs.mul hg,h.limit.abs.mul hg,?_⟩
  filter_upwards [h.tends] with z hz
  exact hz.abs.mul_const _

namespace Scheme.Limit
variable {S : Scheme b γ f} (h : S.Limit φ u)
include h

theorem orbit_dual (ht : 0 ≤ t) (hg : Fisher.Temporal.Dual.Admissible g) (hs : |s| ≤ π/2) :
    Expected ((spinLaw γ).prod volume) (fun z => |orbitChange s (u t) z| * g z.2)
      (Fisher.Temporal.Dual.unitCost γ (Fisher.cubicCap f) (Fisher.information f) * |s|) := by
  have hw := ((h.varying ht).orbital γ s).abs_test (hg.meas.comp measurable_snd)
  apply hw.expect (fun z => mul_nonneg (abs_nonneg _) (hg.nn z.2))
    (fun n z => mul_nonneg (abs_nonneg _) (hg.nn z.2))
  intro n
  obtain ⟨_,_,_,_,_,h₀⟩ := S.slice (φ n) ht
  simp_rw [orbitChange_eq]
  exact Fisher.Temporal.Dual.tested_variation h₀ S.soft (S.cubic _ ht) (S.information _ ht) hg hs

theorem orbit_variation (ht : 0 ≤ t) (s : ℝ) :
    Expected ((spinLaw γ).prod volume) (fun z => |orbitChange s (u t) z|)
      (2 * Fisher.Temporal.cost γ (Fisher.cubicCap f) (Fisher.information f) * |s|) := by
  have hw := ((h.varying ht).orbital γ s).abs_test (measurable_const (a := (1:ℝ)))
  simp only [mul_one] at hw
  apply hw.expect (fun _ => abs_nonneg _) (fun _ _ => abs_nonneg _)
  intro n
  obtain ⟨_,_,_,_,_,h₀⟩ := S.slice (φ n) ht
  rw [two_mul]
  simp_rw [orbitChange_eq]
  exact Fisher.Temporal.variation h₀ S.soft (S.cubic _ ht) (S.information _ ht) s

end Scheme.Limit

end Continuation.Viscosity
end FengWangKac.Boltzmann
