import FengWangKac.BoltzmannHSLwiMix

/-! # Convex permutation-invariant sublevels in the particle Hilbert space -/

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

theorem Core.permuted (hf : Core F) (ρ : Equiv.Perm (Fin n)) : Core (F ∘ relabel ρ) :=
  ⟨hf.regular.comp ((relabel_contDiff ρ).of_le
      (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top))),
    relabel_compact hf.compact ρ,fun _ => hf.pos _⟩

theorem Core.state_permuted (hf : Core F) (ρ : Equiv.Perm (Fin n)) :
    (hf.permuted ρ).state = perm ρ hf.state := by
  apply Lp.ext
  filter_upwards [(hf.permuted ρ).ae,perm_ae ρ hf.state,
    (relabel_measurePreserving ρ).quasiMeasurePreserving.ae hf.ae] with V h₁ h₂ h₃
  exact h₁.trans (h₃.symm.trans h₂.symm)

theorem density_permuted (F : Configuration n → ℝ) (ρ : Equiv.Perm (Fin n))
    (a : ℝ) (V : Configuration n) :
    density a (F ∘ relabel ρ) V = density a F (relabel ρ V) := by
  rw [density,density,blockSum,blockSum,← Equiv.sum_comp ρ (fun i =>
    ‖particleGradient (F ∘ relabel ρ) i V‖^2)]
  simp only [particleGradient_relabel,Function.comp_apply]

theorem information_permuted (F : Configuration n → ℝ) (ρ : Equiv.Perm (Fin n)) (a : ℝ) :
    information a (F ∘ relabel ρ) = information a F := by
  simp_rw [information,density_permuted]
  exact (relabel_measurePreserving ρ).integral_comp' _

/-- Strict core sublevels. Strictness absorbs the cost of cutting out a diagonal. -/
def trial (n : ℕ) (a K : ℝ) : Set (State n) :=
  {x | ∃ F, ∃ hf : Core F, hf.state = x ∧ information a F < K}

def sublevel (n : ℕ) (a K : ℝ) := closure (trial n a K)

theorem trial_permuted (ρ : Equiv.Perm (Fin n)) :
    MapsTo (perm ρ) (trial n a K) (trial n a K) := by
  rintro _ ⟨F,hf,rfl,hi⟩
  exact ⟨_,hf.permuted ρ,hf.state_permuted ρ,(information_permuted F ρ a).trans_lt hi⟩

theorem sublevel_permuted : Symmetric (sublevel n a K) :=
  fun ρ => (trial_permuted ρ).closure (perm ρ).continuous

theorem strict_mix {u v : ℝ} (hu : u < K) (hv : v < K)
    (hα : 0 ≤ α) (hβ : 0 ≤ β₀) (he : α + β₀ = 1) :
    α*u + β₀*v < K := by
  refine lt_of_le_of_lt (add_le_add (mul_le_mul_of_nonneg_left (le_max_left u v) hα)
    (mul_le_mul_of_nonneg_left (le_max_right u v) hβ)) ?_
  rw [← add_mul,he,one_mul]
  exact max_lt hu hv

theorem trial_convex (ha : 0 < a) : Convex ℝ (trial n a K) := by
  rintro _ ⟨F,hf,rfl,hf'⟩ _ ⟨G,hg,rfl,hg'⟩ α β hα hβ he
  exact ⟨_,hf.mix hg hα hβ,hf.mix_state hg hα hβ,
    (hf.information_mix hg hα hβ he ha).trans_lt (strict_mix hf' hg' hα hβ he)⟩

theorem sublevel_convex (ha : 0 < a) : Convex ℝ (sublevel n a K) :=
  (trial_convex ha).closure

end ParticleFI
end FengWangKac.Boltzmann
