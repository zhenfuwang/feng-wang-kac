import FengWangKac.BoltzmannHSUrRegularity
import FengWangKac.BoltzmannCriticalBarrier
import FengWangKac.BoltzmannAppendixFirstHit

/-! # First contact with an exponential ceiling started at a positive time -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace SliceBound

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
open Partial Relaxation Fisher.LocalCap
variable {b' : Angular} {γ₂ τ₁ Y₀ Z₀ j₀ : ℝ}

theorem shifted_contact (hu : LogSolution b γ u T c C a A L)
    (hs : s ∈ Icc 0 T) (hM : 0 < M) (hd : 0 ≤ d)
    (hi : ∀ v, u s v < M) (ht : t ∈ Icc s T)
    (hv : exp (d*(t-s))*M ≤ u t v) :
    ∃ r ∈ Ioc 0 (T-s), ∃ w,
      exp (-(d*r))*u (s+r) w = M ∧
      ∀ p ∈ Icc 0 r, ∀ y, exp (-(d*p))*u (s+p) y ≤ M := by
  let g := fun p y => exp (-(d*p))*u (s+p) y
  have hh (p) (hp : p ∈ Icc 0 (T-s)) : s+p ∈ Icc 0 T :=
    ⟨add_nonneg hs.1 hp.1,by linarith only [hp.2]⟩
  have hc : ContinuousOn (Function.uncurry g) (Icc 0 (T-s) ×ˢ (univ : Set Velocity)) := by
    have hm : MapsTo (fun z : ℝ × Velocity => (s+z.1,z.2))
        (Icc 0 (T-s) ×ˢ (univ : Set Velocity)) (Icc 0 T ×ˢ (univ : Set Velocity)) :=
      fun _ hz => ⟨hh _ hz.1,hz.2⟩
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_fst).neg).continuousOn.mul
      ((joint hu).comp (by fun_prop) hm)
  obtain ⟨R,hR⟩ := Decay.gaussian_far C hu.initial.bounds.decay (half_pos hM)
  have h₀ (v) : g 0 v < M := by simpa [g] using hi v
  have hr (p) (hp : p ∈ Icc 0 (T-s)) (y) (hy : M ≤ g p y) :
      ∃ w, ‖w‖ ≤ R ∧ M ≤ g p w := by
    refine ⟨y,?_,hy⟩
    by_contra! hf
    have hb := hu.slice (s+p) (hh p hp)
    have he := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hd hp.1))
    have h := hy.trans ((mul_le_of_le_one_left (hb.density.pos y).le he).trans
      ((hb.bounds.upper y).trans (hR y hf.le)))
    exact (half_lt_self hM).not_ge h
  have hy : M ≤ g (t-s) v := by
    unfold g
    rw [add_sub_cancel,exp_neg,le_inv_mul_iff₀ (exp_pos _)]
    exact hv
  obtain ⟨r,hr',hh',w,hw⟩ := Regularized.first_hit hc h₀ hr
    ⟨sub_nonneg.mpr ht.1,sub_le_sub_right ht.2 s⟩ hy
  exact ⟨r,hr',w,hw,hh'⟩

end SliceBound
end FengWangKac.Boltzmann.Continuation.Viscosity
