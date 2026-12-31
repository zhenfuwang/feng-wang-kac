import FengWangKac.BoltzmannHSEcgVersion

/-! # A local half-Hölder bound combined with global integral estimates -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LocalMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}

variable {p q : Pair} {δ₀ R₀ C₀ C₁ κ₀ : ℝ}
open Fisher.LocalCap

variable {F₀ : Velocity → ℝ} {U : Frame}

open scoped NNReal
variable {Q Y₀ V₀ R₁ N₀ : ℝ → ℝ} {k₀ : ℝ≥0} {α₀ ρ₁ δ₁ ε₁ η₀ a₁ b₀ b₁ : ℝ}


namespace Interior


namespace Bootstrap

variable {j j₀ : Direction → ℝ}

open scoped Classical

namespace Flow

namespace Raw
variable {J : Spin} {F₁ : Spin → ℝ}
structure Patch (g : Velocity → ℝ) (X M : ℝ) : Prop extends Density g where
  lower : 1 ≤ M
  cubic : Expected volume (fun v => g v^3) M
  turn : Turns g M
  control : Controlled g (X+2) M (1/2)

theorem patch (hl : S.Limit φ u) (ht : 0 ≤ t)
    (hg : Controlled (value (u t)) (X+2+4) K (1/2)) (hK : 1 ≤ K) :
    ∃ M, Patch (version (u t)) X M := by
  let M := max K (max (Fisher.cubicCap f) (8*(1+Fisher.information f)))
  have hM : K ≤ M := le_max_left _ _
  have hf := hl.density t ht
  have hd := version_density hf
  have he := version_ae hf
  have hx (x : Velocity) (hx : ‖x‖ ≤ X+2) :=
    at_regular hf hg (zero_le_one.trans hK) (by norm_num) hx
  refine ⟨M,hd,hK.trans hM,?_,?_,?_⟩
  · have hh := hl.cubic ht
    have h₀ : (fun x => version (u t) x ^ 3) =ᵐ[volume] (fun x => u t x ^ 3) :=
      he.mono fun _ hw => congrArg (fun z : ℝ => z^3) hw
    exact ⟨hh.integrable.congr h₀.symm,(integral_congr_ae h₀).trans_le
      (hh.le.trans ((le_max_left _ _).trans (le_max_right _ _)))⟩
  · intro v s hs
    exact (limit_turn hl ht hd he v s hs).trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) hs.1.le)
  constructor
  · intro x h
    rw [hx _ h]
    exact ⟨(hg.1 x (by linarith)).1,(hg.1 x (by linarith)).2.trans hM⟩
  intro x hx' y hy'
  rw [hx _ hx',hx _ hy']
  exact (hg.2 _ (by linarith) _ (by linarith)).trans
    (mul_le_mul_of_nonneg_right hM (by positivity))

theorem Patch.pos (h : Patch g X M) : 0 < M := zero_lt_one.trans_le h.lower

theorem Patch.square (h : Patch g X M) : Expected volume (fun w => g w^2) (2*M) := by
  have hm : Expected volume g 1 := ⟨h.integrable,h.mass.le⟩
  refine ((hm.add h.cubic).mono (h.measurable.pow_const _) (fun _ => sq_nonneg _)
    (fun w => ?_)).trans (by linarith [h.lower])
  nlinarith only [h.nonneg w,mul_nonneg (h.nonneg w) (sq_nonneg (g w-1)),sq_nonneg (g w)]

theorem Patch.bound (h : Patch g X M) (hx : ‖x‖ ≤ X) (hz : ‖z-x‖ ≤ 1) : g z ≤ M :=
  (h.control.1 z (by linarith [norm_sub_norm_le z x])).2

theorem Patch.change (h : Patch g X M) (hx : ‖x‖ ≤ X) (hz : ‖z-x‖ ≤ 1) :
    |g z-g x| ≤ M * √‖z-x‖ := by
  rw [Real.sqrt_eq_rpow]
  exact h.control.2 _ (by linarith [norm_sub_norm_le z x]) _ (by linarith)

end Raw
end Flow
end Bootstrap
end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
