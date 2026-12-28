import FengWangKac.LandauStageEnergy
import FengWangKac.HigherTraceScore

/-! # Transfer of the quadratic Hessian barrier to the limiting solution -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac
namespace Landau
open Bernstein Higher HigherBernstein

variable {t T s τ r K M C c B L R A d m α β δ ε η a₀ b₀ y₀ X Y U V S : ℝ}
variable {v w x y z p q ξ ζ : Velocity} {f g h ψ : Velocity → ℝ}
variable {u b l : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
variable {σ₀ : DiffusionFrame} {a : InitialBounds} {i j k : Fin 3}
variable {I J : Word} {n N k₀ m₀ j₀ i₀ : ℕ} {P Q : ℝ → ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace Stage
open Cut
variable {Z : Extraction a B T f}

theorem transfer (Z : Extraction a B T f) (x : Velocity) :
    ∃ M C : ℝ, ∀ t ∈ Ioc 0 Z.τ, ∀ y,
      orderedSquare 2 (Z.u t) y ≤ parabola x (scale a*(bracket x^4*f x^2)) M C t y := by
  obtain ⟨r,hr,hi⟩ := initial_energy Z.family x
  obtain ⟨K,hK,L,hL,he⟩ := evolution Z
  have := Z.uniform.size
  obtain ⟨M,_,C,_,h⟩ := local_growth hK hL (by positivity : 0 < 3^2*Z.K^2) hr
  let A := scale a*(bracket x^4*f x^2)
  have hA : 0 ≤ A := mul_nonneg (scale_nonneg _) (by positivity)
  refine ⟨M,C,fun t ht y => ?_⟩
  have hc : Continuous (fun s => parabola x A M C s y) := by unfold parabola; fun_prop
  refine le_of_tendsto_of_tendsto (energy_limit Z ht y)
    (hc.continuousAt.tendsto.comp (Z.clock_limit (Ioc_subset_Icc_self ht))) ?_
  filter_upwards [hi,he] with n hn hn'
  exact h hA ((Z.family.solves n).spatial.square 2) hn' (energy_bound Z n) hn
    _ (Z.family.clock_mem n t) y

theorem hessian_energy (g : Velocity → ℝ) (y : Velocity) :
    hessianSquare g y ≤ 9*orderedSquare 2 g y := by
  calc
    _ ≤ ∑ _ : Fin 3, ∑ _ : Fin 3, orderedSquare 2 g y := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      rw [← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) (word_le (I := [i,j]) (m := 2) rfl g y) 2).trans_eq
        (Real.sq_sqrt (square_nonneg _ _ _))
    _ = _ := by simp; ring

theorem trace_near (Z : Extraction a B T f) (x : Velocity) :
    ∀ᶠ z : ℝ × Velocity in 𝓝 (0,x), 0 < z.1 →
      hessianRatio (Z.u z.1) z.2 / bracket z.2 ^ 4 ≤ 9*scale a+1 := by
  obtain ⟨M,C,h⟩ := transfer Z x
  let A := scale a*(bracket x^4*f x^2)
  let H := fun z : ℝ × Velocity => 9*parabola x A M C z.1 z.2
  let G := fun z : ℝ × Velocity => (9*scale a+1)*bracket z.2^4*(Z.u z.1 z.2)^2
  have hH : Continuous H := by unfold H parabola; fun_prop
  have hG : Continuous G := by
    have hc : Continuous (fun z : ℝ × Velocity => Z.u z.1 z.2) := Z.continuous
    unfold G bracket
    fun_prop
  have h₀ : H (0,x) < G (0,x) := by
    have := Z.family.density.pos x
    have := bracket_pos x
    simp only [H,G,A,parabola,Z.initial,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),
      mul_zero,zero_add]
    linarith only [show 0 < bracket x^4*f x^2 by positivity]
  filter_upwards [(continuous_fst.continuousAt (x := ((0:ℝ),x))).eventually (gt_mem_nhds Z.positive),
    (isOpen_lt hH hG).mem_nhds h₀] with z hz hg
  intro ht
  have hp := Z.pos (show z.1 ∈ Icc 0 Z.τ from ⟨ht.le,hz.le⟩) z.2
  have := bracket_pos z.2
  rw [hessianRatio,div_le_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  exact (hessian_energy _ _).trans ((mul_le_mul_of_nonneg_left
    (h _ ⟨ht,hz.le⟩ z.2) (by norm_num : (0:ℝ) ≤ 9)).trans (le_of_lt hg))

end Stage

end Landau

end FengWangKac
