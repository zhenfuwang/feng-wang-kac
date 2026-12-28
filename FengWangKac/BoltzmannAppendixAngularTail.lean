import FengWangKac.BoltzmannAppendixDiagonal

/-! # Bounds on angular tails with a variable upper endpoint -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x₀ y₀ z ξ η : Velocity} {h h₀ g₀ f₀ : Velocity → ℝ}
variable {D' U U' V₀ B' σ₀ σ₁ α₀ L₀ L₁ L₂ R₀ t₀ T₀ : ℝ}
variable {k₀ m₀ j₀ : ℕ} {u₀ : ℝ → Velocity → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ} {rates : ℕ → Rate}
variable {stops : ℕ → ℝ} {φ : ℕ → ℕ} {P : Velocity →L[ℝ] ℝ}

def angularTail (β : ℝ → ℝ) (ν θ ε r s : ℝ) :=
  ∫ t in Ioc s r, grazingDensity β ν θ ε t

def tailMultiplier (β : ℝ → ℝ) (ν θ ε r s : ℝ) :=
  angularTail β ν θ ε r s / grazingDensity β ν θ ε s

theorem tail_measurable (h : PowerAngles b β ν₀ θ l D) (ε r : ℝ) :
    Measurable (angularTail β ν₀ θ ε r) := by
  let G := fun z : ℝ × ℝ => (Ioc z.1 r).indicator (grazingDensity β ν₀ θ ε) z.2
  have hm : Measurable G := by
    unfold G indicator
    exact Measurable.ite ((measurableSet_lt measurable_fst measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const))
      ((h.density_measurable ε).comp measurable_snd) measurable_const
  have hh := hm.stronglyMeasurable.integral_prod_right' (ν := volume)
  simp only [G,integral_indicator measurableSet_Ioc] at hh
  exact hh.measurable

theorem tail_nonneg (h : PowerAngles b β ν₀ θ l D) (he : 0 < ε) (hr : r ≤ θ)
    (hs : 0 ≤ s) : 0 ≤ angularTail β ν₀ θ ε r s :=
  setIntegral_nonneg measurableSet_Ioc fun _ ht =>
    (h.density_pos he (Ioc_subset_Ioc hs hr ht)).le

theorem tail_diameter (h : PowerAngles b β ν₀ θ l D) (he : 0 < ε) (hr : r ≤ θ)
    (hs : s ∈ Ioc 0 r) :
    angularTail β ν₀ θ ε r s ≤ D/l*r*grazingDensity β ν₀ θ ε s := by
  have hm : Ioc s r ⊆ Ioc 0 θ := Ioc_subset_Ioc hs.1.le hr
  have hi := (h.density_integrable he).mono_set hm
  have hD := h.upper_pos
  have hl := h.lower_pos
  have hu : ∀ t ∈ Ioc s r, grazingDensity β ν₀ θ ε t ≤ D*(s+ε)^(-1-ν₀) :=
    fun t ht => (h.density_bounds he (hm ht)).2.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (add_pos hs.1 he) (by linarith [ht.1])
        (by linarith [h.exponent.1])) hD.le)
  refine (integral_mono_ae hi (integrableOn_const measure_Ioc_lt_top.ne)
    ((ae_restrict_mem measurableSet_Ioc).mono hu)).trans ?_
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le hs.2]
  have hp := add_pos hs.1 he
  have hh := hs.1.trans_le hs.2
  refine (mul_le_mul_of_nonneg_right (sub_le_self _ hs.1.le) (by positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (h.density_bounds he (Ioc_subset_Ioc_right hr hs)).1 (by positivity))
  exact le_of_eq (by field_simp)

theorem tail_horizon (h : PowerAngles b β ν₀ θ l D) (he : 0 < ε) (hr : r ≤ θ)
    (hs : s ∈ Ioc 0 r) :
    angularTail β ν₀ θ ε r s ≤ D/(ν₀*l)*(s+ε)*grazingDensity β ν₀ θ ε s := by
  have hm := Ioc_subset_Ioc_left (b := θ) hs.1.le
  refine le_trans ?_ (h.tail_integral he (Ioc_subset_Ioc_right hr hs))
  exact setIntegral_mono_set ((h.density_integrable he).mono_set hm)
    ((ae_restrict_mem measurableSet_Ioc).mono fun _ ht => (h.density_pos he (hm ht)).le)
    (Eventually.of_forall (Ioc_subset_Ioc_right hr))

end Appendix

end FengWangKac.Boltzmann
