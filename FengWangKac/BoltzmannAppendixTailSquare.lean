import FengWangKac.BoltzmannAppendixAngularTail

/-! # Uniform angular second moment and square integrability of the tail multiplier -/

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

theorem angle_second (hb : b.Folded) (hν : 0 < ν₀) (he : 0 < ε) (θ : ℝ) :
    Expected (regularAngles b ν₀ θ ε) (fun s => s^2) ((π/2)^2*b.betaTwo) := by
  have hh := regularAngles_le hν he b θ
  refine ((angular_expected hh).scale (sq_nonneg (π/2))).mono_ae
    (by fun_prop) (ae_of_all _ fun _ => sq_nonneg _) ?_
  filter_upwards [angular_range hb hh] with s hs
  have ha := mul_le_mul_of_nonneg_left (Real.mul_le_sin hs.1.le hs.2)
    (half_pos Real.pi_pos).le
  rw [← mul_assoc,show π/2*(2/π) = 1 by field_simp,one_mul] at ha
  exact (pow_le_pow_left₀ hs.1.le ha 2).trans_eq (mul_pow _ _ _)

def multiplierPrice (ν l D : ℝ) := max (D/l) (D/(ν*l))

theorem multiplier_bound (h : PowerAngles b β ν₀ θ l D) (he : 0 < ε)
    (hr : r ≤ θ) (hs : s ∈ Ioc 0 r) :
    tailMultiplier β ν₀ θ ε r s ∈ Icc 0 (multiplierPrice ν₀ l D * min r (s+ε)) := by
  have hp := h.density_pos he (Ioc_subset_Ioc_right hr hs)
  refine ⟨div_nonneg (tail_nonneg h he hr hs.1.le) hp.le,?_⟩
  by_cases hd : r ≤ s+ε
  · rw [min_eq_left hd,tailMultiplier,div_le_iff₀ hp]
    exact (tail_diameter h he hr hs).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (hs.1.le.trans hs.2)) hp.le)
  rw [min_eq_right (le_of_not_ge hd),tailMultiplier,div_le_iff₀ hp]
  exact (tail_horizon h he hr hs).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (add_pos hs.1 he).le) hp.le)

theorem tail_square (h : PowerAngles b β ν₀ θ l D) (he : ε ∈ Ioc (0:ℝ) 1)
    (hr : r ≤ θ) :
    Expected (volume.restrict (Ioc 0 r))
      (fun s => angularTail β ν₀ θ ε r s ^ 2 / grazingDensity β ν₀ θ ε s)
      (ratioCost ν₀ θ l D) := by
  let F := fun s => (D/(ν₀*l)*(s+ε))^2 * grazingDensity β ν₀ θ ε s
  have hm : Ioc 0 r ⊆ Ioc 0 θ := Ioc_subset_Ioc_right hr
  have ht := h.tail_square he
  have hi : IntegrableOn F (Ioc 0 θ) := ht.integrable
  have hh : Expected (volume.restrict (Ioc 0 r)) F (ratioCost ν₀ θ l D) :=
    ⟨hi.mono_set hm,(setIntegral_mono_set hi
      ((ae_restrict_mem measurableSet_Ioc).mono fun s hs =>
        mul_nonneg (sq_nonneg _) (h.density_pos he.1 hs).le)
      (Eventually.of_forall hm)).trans ht.le⟩
  refine hh.mono_ae (((tail_measurable h ε r).pow_const 2).div (h.density_measurable ε)) ?_ ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact div_nonneg (sq_nonneg _) (h.density_pos he.1 (hm hs)).le
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [div_le_iff₀ (h.density_pos he.1 (hm hs))]
  refine (pow_le_pow_left₀ (tail_nonneg h he.1 hr hs.1.le) (tail_horizon h he.1 hr hs) 2).trans_eq ?_
  unfold F
  ring

end Appendix

end FengWangKac.Boltzmann
