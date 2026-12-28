import FengWangKac.LandauCutGrowth

/-! # Uniform polynomial comparison on arbitrary closed time windows -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac
namespace Landau
open Bernstein Higher HigherBernstein

variable {t T s τ r K M C c B L R A d m α β δ ε η a₀ b₀ y₀ X Y U V : ℝ}
variable {v w x y z p q ξ ζ : Velocity} {f g h ψ : Velocity → ℝ}
variable {u b l : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
variable {S : DiffusionFrame} {a : InitialBounds} {i j k : Fin 3}
variable {I J : Word} {n N k₀ m₀ j₀ i₀ : ℕ} {P Q : ℝ → ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace Cut

open Walk
variable {seq : ℕ → Velocity → ℝ} {φ : ℕ → ℕ} {ι : Type*} [Fintype ι]

theorem upper_growth (n : ℕ) (T : ℝ) (hk : 0 < K) (hl : 0 < L) (ha : 0 < A) :
    ∃ H : ℝ, 0 < H ∧ ∀ ⦃u s τ R⦄, 0 ≤ s → τ ≤ T →
      ContinuousOn (Function.uncurry u) (Icc s τ ×ˢ univ) →
      (∀ t ∈ Icc s τ, ContDiff ℝ ∞ (u t)) → (∀ t ∈ Icc s τ, Supported (u t) R) →
      (∀ x, u s x ≤ A*weight n x) → Evolves n K L s τ u →
      ∀ t ∈ Icc s τ, ∀ x, u t x ≤ H*weight n x := by
  obtain ⟨C,hc,hb⟩ := weight_laplacian n
  let d := C*L+2*K+1
  have hd : 0 < d := by unfold d; positivity
  refine ⟨exp (d*T)*(A+1),by positivity,?_⟩
  intro u s τ R hs hτ hu hf hr hi ht t h x
  let b := fun r => u (s+r)
  have hm : MapsTo (s+·) (Icc (0:ℝ) (τ-s)) (Icc s τ) := by
    intro r h'
    exact ⟨by dsimp; linarith [h'.1],by dsimp; linarith [h'.2]⟩
  have hj : ContinuousOn (Function.uncurry b) (Icc 0 (τ-s) ×ˢ univ) :=
    hu.comp (f := fun z : ℝ × Velocity => (s+z.1,z.2)) (by fun_prop)
      (fun z hz => ⟨hm hz.1,hz.2⟩)
  have hb' : b (t-s) x ≤ exp (d*(t-s))*(A+1)*weight n x := by
    refine barrier (R := R) hj (weight_pos n) (weight_smooth n).continuous hd.le
      (by positivity) ?_ ?_ ?_ ⟨sub_nonneg.mpr h.1,sub_le_sub_right h.2 _⟩ x
    · intro r h' y hy
      rw [show b r y = 0 from hr _ (hm h') y hy]
      exact mul_nonneg (by positivity) (weight_pos n y).le
    · intro y
      simp only [b,add_zero]
      exact (hi y).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1)) (weight_pos n y).le)
    intro r h' y M hM hm' he
    have hp : 0 < b r y := by rw [he]; exact mul_pos (by linarith) (weight_pos _ _)
    have hi' : s+r ∈ Ioc s τ := ⟨by linarith [h'.1],(hm (Ioc_subset_Icc_self h')).2⟩
    obtain ⟨X,hX,hg⟩ := ht _ hi' y hp
    refine ⟨X,?_,hg.contact hk hl hc hb (hf _ (Ioc_subset_Icc_self hi')) (by linarith) hm' he⟩
    simpa only [Function.comp_def,mul_one] using
      hX.comp r ((hasDerivAt_id' r).const_add s).hasDerivWithinAt hm
  have hh := h.2.trans hτ
  rw [show b (t-s) x = u t x from congrArg (fun a => u a x) (by ring : s+(t-s) = t)] at hb'
  refine hb'.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (by linarith) hd.le)) (by positivity)) (weight_pos _ _).le)

end Cut

end Landau

end FengWangKac
