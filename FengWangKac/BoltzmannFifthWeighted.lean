import FengWangKac.BoltzmannFifthShare

/-! # Summing the inverse-square error without paying a Fisher bound for every pair -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Late
open JointEntropyPair Sharp Sums InformationTheory LongTime Relaxation Appendix

variable {n k m : ℕ} {i j : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {p : Pair} {σ : Direction} {V : Configuration n} {F G : Configuration n → ℝ}
variable {x y z h X Y S I : ℝ} {Z : ∀ n, ℝ → State n}
variable {μ : Measure Velocity} {seq : ℕ → Velocity → ℝ} {φ : ℕ → ℕ}
variable {ξ η : Velocity} {ρ κ : ℝ} {ι : Type*}
open ParticleFI ParticleFI.Marginal
variable {P : Configuration n → Configuration n} {χ : Configuration n → ℝ}
variable {U H : Configuration n → Velocity}
variable {J : ℝ}

def singularShare (i j : Fin n) (V : Configuration n) :=
  share i j V * (‖V i-V j‖^2)⁻¹

theorem singular_nonneg (i j : Fin n) (V : Configuration n) : 0 ≤ singularShare i j V :=
  mul_nonneg ((share_passive i j).range V).1 (inv_nonneg.mpr (sq_nonneg _))

theorem singular_hardy (hf : FisherLaw F I) (hs : HasWeakScore F P)
    (hp : Integrable (fun V => ‖P V i‖^2 * F V)) (j : Fin n) :
    Expected volume (fun V => singularShare i j V * F V)
      (∫ V, share i j V * (‖P V i‖^2 * F V)) := by
  by_cases h : i = j
  · subst j
    have hx : (fun V => singularShare i i V * F V) = (fun _ => (0:ℝ)) := by
      ext V
      simp [singularShare]
    rw [hx]
    refine ⟨integrable_zero _ _ _,?_⟩
    rw [integral_zero]
    exact integral_nonneg_of_ae (hf.nonneg.mono fun V hV =>
      mul_nonneg ((share_passive i i).range V).1 (mul_nonneg (sq_nonneg _) hV))
  simpa only [singularShare,mul_assoc] using (share_passive i j).pair hs
    hf.integrable hf.nonneg hp h

theorem summed (hf : FisherLaw F I) (i : Fin n) :
    Expected volume (fun V => ∑ j, singularShare i j V * F V) (I^2) := by
  obtain ⟨P,hs,hp⟩ := hf.fisher.exists_weakScore hf.level hf.integrable hf.nonneg
  refine (Expected.sum Finset.univ (fun j _ => singular_hardy hf hs (hp i).1 j)).trans ?_
  have ht (j : Fin n) (_ : j ∈ Finset.univ) := (share_passive i j).integrable (hp i).1
  rw [← integral_finset_sum _ ht]
  simp only [← Finset.sum_mul,share_total,one_mul]
  exact (hp i).2

def totalSingular (V : Configuration n) := ∑ i, ∑ j, singularShare i j V

theorem total_nonneg (V : Configuration n) : 0 ≤ totalSingular V :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => singular_nonneg i j V

theorem total_hardy (hf : FisherLaw F I) :
    Expected volume (fun V => totalSingular V * F V) (n*I^2) := by
  have he := Expected.sum Finset.univ (fun i _ => summed hf i)
  simpa only [totalSingular,Finset.sum_mul,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] using he

end Late
end FengWangKac.Boltzmann
