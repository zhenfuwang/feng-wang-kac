import FengWangKac.BoltzmannHSEnShell
import FengWangKac.BoltzmannHSLhHardy

/-! # Iteration for a one-sided bound on all radii larger than a cutoff -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Fisher.LocalCap
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport

variable {v₀ v w x y z X Y Z U D' : Velocity} {e d : Direction} {f g : Velocity → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ η γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ}
variable {q p : Pair} {b : Angular} {W : Pair → ℝ} {S : Shell}


namespace Nested
variable {H J G P Q V W' I j k ι : ℝ}

/-- Absorb a term involving the largest value on the same half-line.
The choice of a positive lower endpoint avoids assumptions at radius zero. -/
theorem iterate {F : ℝ → ℝ} {r₀ : ℝ}
    (hb : ∃ B, ∀ r ≥ r₀, F r ≤ B)
    (hs : ∀ A, (∀ r ≥ r₀, F r ≤ A) → ∀ r ≥ r₀, F r ≤ K + A / 2) :
    ∀ r ≥ r₀, F r ≤ 2*K := by
  let S := F '' Ici r₀
  obtain ⟨B,hB⟩ := hb
  have hb' : BddAbove S := ⟨B,by rintro _ ⟨r,hr,rfl⟩; exact hB r hr⟩
  have hl : ∀ r ≥ r₀, F r ≤ sSup S := fun r hr => le_csSup hb' ⟨r,hr,rfl⟩
  have hu : sSup S ≤ K + sSup S/2 :=
    csSup_le ⟨F r₀,r₀,mem_Ici.mpr le_rfl,rfl⟩ (by rintro _ ⟨r,hr,rfl⟩; exact hs _ hl r hr)
  intro r hr
  exact (hl r hr).trans (by linarith)

def Growth (g : Velocity → ℝ) (x : Velocity) (r₀ α J : ℝ) : Prop :=
  ∀ s ≥ r₀, (∫ v in closedBall x s, g v) ≤ J * s^α

theorem iterate_growth {r₀ : ℝ} (hr₀ : 0 < r₀) (hν : 0 < ν₀)
    (hI : Integrable g) (hg : ∀ v, 0 ≤ g v)
    (hs : ∀ J, 0 ≤ J → Growth g x r₀ ν₀ J → Growth g x r₀ ν₀ (K + J/2)) :
    Growth g x r₀ ν₀ (2*K) := by
  let F := fun r : ℝ => (∫ v in closedBall x r, g v) / r^ν₀
  have h : ∀ {J}, (∀ r ≥ r₀, F r ≤ J) ↔ Growth g x r₀ ν₀ J := by
    intro J
    unfold Growth F
    exact forall_congr' fun r => forall_congr' fun hr => div_le_iff₀
      (Real.rpow_pos_of_pos (hr₀.trans_le hr) _)
  refine h.mp (iterate ⟨(∫ v, g v) / r₀^ν₀,fun r hr => ?_⟩ fun J hj => h.mpr
    (hs J ?_ (h.mp hj)))
  · exact div_le_div₀ (integral_nonneg hg) (setIntegral_le_integral hI (ae_of_all _ hg))
      (by positivity) (Real.rpow_le_rpow hr₀.le hr hν.le)
  exact le_trans (div_nonneg (integral_nonneg hg) (by positivity : 0 ≤ r₀^ν₀)) (hj _ le_rfl)

open Clipped

def weighted (g : Velocity → ℝ) (x : Velocity) (p r : ℝ) (v : Velocity) :=
  g v * inverse p r (v-x)

theorem inverse_ceiling (hr : 0 < r) (hp : 0 < P) (y : Velocity) :
    inverse P r y ≤ r^(-(2*P)) := by
  refine (inverse_le hr hp y).trans_eq ?_
  rw [← Real.rpow_natCast_mul hr.le]
  norm_num

theorem weighted_int (hg : ∀ v, 0 ≤ g v) (hI : Integrable g)
    (hr : 0 < r) (hp : 0 < P) (x : Velocity) :
    Integrable (weighted g x P r) := by
  have hm : Continuous (fun v : Velocity => inverse P r (v-x)) :=
    (show Differentiable ℝ (inverse P r) from
      fun v => (inverse_deriv hr P v).differentiableAt).continuous.comp
        (continuous_id.sub continuous_const)
  refine (hI.mul_const (r^(-(2*P)))).mono' (hI.aestronglyMeasurable.mul
    hm.aestronglyMeasurable) (ae_of_all _ fun v => ?_)
  rw [weighted,Real.norm_of_nonneg (mul_nonneg (hg _) (inverse_pos hr _ _).le)]
  exact mul_le_mul_of_nonneg_left (inverse_ceiling hr hp _) (hg _)

end Nested
end Fisher.LocalCap
end FengWangKac.Boltzmann
