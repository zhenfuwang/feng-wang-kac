import FengWangKac.BoltzmannHSLwrWeight

/-! # Compactly supported quartic tests and expected one-pair costs -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace ParticleFI

open MeasureTheory
open scoped ContDiff ENNReal

variable {n : ℕ} {i j : Fin n} {V W : Configuration n} {p : Pair} {σ e d : Direction}
variable {F G H : Configuration n → ℝ} {x y z : State n} {C : Set (State n)}
variable {b : Angular} {γ ε δ Λ c h s t a r M K L : ℝ}

variable {τ u ν₀ l D : ℝ} {β : ℝ → ℝ}
variable {f g q : C(Direction, ℝ)} {R : Orthogonal}

variable {P : ℝ → SphereOperator} {ξ η v w u₀ : Velocity}
variable {A : Velocity →L[ℝ] Velocity} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

variable {α β₀ : ℝ} {π₀ : Equiv.Perm (Fin n)}

namespace Marginal
open LongTime KacFisherPropagation

variable {k : ℕ} {ι : Fin k ↪ Fin n} {i₀ j₀ : Fin k} {X₀ Y₀ : Configuration k}
variable {P₀ Q₀ : Configuration k → ℝ} {Y : Configuration n → Velocity}
variable {C₀ A₀ I : ℝ} {f₀ : Velocity → ℝ}

open Sums

def clipped (m : ℕ) (i : Fin n) (V : Configuration n) := mask m V * ‖V i‖^4

def budget4 (m : ℕ) (F : Configuration n → ℝ) (i : Fin n) := expect F (clipped m i)

theorem smooth_fourth (i : Fin n) : ContDiff ℝ 2 (fun V : Configuration n => ‖V i‖^4) := by
  simp_rw [show 4 = 2 * 2 by norm_num,pow_mul]
  exact ((contDiff_apply ℝ Velocity i).norm_sq (𝕜 := ℝ)).pow 2

theorem quartic_test (n m : ℕ) : ∃ L, TestBound (mask (n := n) m * quartic) L :=
  test_bound (mask_smooth _ (ContDiff.sum fun i _ => smooth_fourth i)) (mask_compact _ _)

theorem budget4_expected (hf : Integrable F) (m : ℕ) (i : Fin n) :
    Expected volume (fun V => clipped m i V * F V) (budget4 m F i) := by
  obtain ⟨_,h⟩ := test_bound (mask_smooth m (smooth_fourth i)) (mask_compact _ _)
  exact ⟨hf.bdd_mul h.smooth.continuous.aestronglyMeasurable ⟨_,h.value⟩,le_rfl⟩

theorem clipped_sum (hf : Integrable F) (m : ℕ) :
    (∑ i, budget4 m F i) = expect F (mask m * quartic) := by
  unfold budget4 expect quartic
  simp_rw [Pi.mul_apply,Finset.mul_sum,Finset.sum_mul]
  exact (integral_finset_sum _ (fun i _ => (budget4_expected hf m i).integrable)).symm

theorem masked_step (W : Rate) (i j : Fin n) (G : Configuration n → ℝ)
    (m : ℕ) (V : Configuration n) :
    Boltzmann.step W i j (mask m * G) V = mask m V * Boltzmann.step W i j G V := by
  simp only [Boltzmann.step,Pi.mul_apply,mask_invariant,← mul_sub,mul_left_comm (W _),
    integral_const_mul]

theorem quartic_pair_bound (hf : FisherLaw F I) (hb : First b) (hγ : VerySoft γ)
    (hδ : 0 < δ) (hij : i ≠ j) (m : ℕ) :
    ‖collision (full b γ) F (mask m * quartic) i j‖ ≤ angularCost b *
      (2*δ*(budget4 m F i + budget4 m F j) + δ⁻¹*(1+I^2)) := by
  have hm : Expected volume F 1 := ⟨hf.integrable,hf.mass.le⟩
  have hh := (hm.add (hf.hardy hij)).scale (inv_nonneg.mpr hδ.le)
  have ha := ((budget4_expected hf.integrable m i).add (budget4_expected hf.integrable m j)).scale
    (mul_nonneg zero_le_two hδ.le)
  have hd := (ha.add hh).scale (angularCost_nonneg b)
  refine le_trans (norm_integral_le_of_norm_le hd.integrable ?_) hd.le
  filter_upwards [hf.nonneg] with V hv
  let p := extract i j V
  rw [masked_step,norm_mul,norm_mul,Real.norm_of_nonneg hv,Real.norm_of_nonneg (mask_range m V).1]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (quartic_step hγ hδ hij hb V) (mask_range m V).1) hv).trans ?_
  have he := mul_le_of_le_one_left (show 0 ≤ δ⁻¹*(F V + (speed p^2)⁻¹*F V) by positivity)
    (mask_range m V).2
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (add_le_add_left he (2*δ*(clipped m i V*F V + clipped m j V*F V))) (angularCost_nonneg b))
  unfold p clipped twoFourth extract
  ring

end Marginal
end ParticleFI
end FengWangKac.Boltzmann
