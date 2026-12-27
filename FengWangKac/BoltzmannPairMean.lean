import FengWangKac.BoltzmannDoubleStat

/-! # Exact conditional expectation of double differences -/

noncomputable section
open MeasureTheory Real Finset Filter
open scoped InnerProductSpace Topology ENNReal

namespace FengWangKac.Boltzmann.Sums
open Sharp.Rosenthal Sharp.Ghost

variable {n N : ℕ} {A B C D a b c d s t r p q : ℝ}
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
variable {G : Set (Fin n → α)} {H : α × α → ℝ} {g : α → ℝ}

theorem Centered.mean_zero (hc : Centered μ H) (hi : Integrable H (μ.prod μ)) :
    (∫ z, H z ∂μ.prod μ) = 0 := by
  rw [integral_prod _ hi]
  exact integral_eq_zero_of_ae hc.row

theorem Centered.delta_mean (hc : Centered μ H) (hi : Integrable H (μ.prod μ))
    {x : Fin n → α} (hr : ∀ i, Integrable (fun y => H (x i,y)) μ ∧ (∫ y, H (x i,y) ∂μ) = 0)
    {i j : Fin n} (hij : i ≠ j) :
    Integrable (fun y => delta H (x,y) i j) (law μ n) ∧
    (∫ y, delta H (x,y) i j ∂law μ n) = H (x i,x j) := by
  have hu := (eval_law μ j).integrable_comp_of_integrable (hr i).1
  have hv := (eval_law μ i).integrable_comp_of_integrable (hr j).1
  have hw := (pair_law hij μ).integrable_comp_of_integrable hi
  have hk := integrable_const (μ := law μ n) (H (x i,x j))
  have hs : (fun y : Fin n → α => delta H (x,y) i j) =
      ((fun _ => H (x i,x j)) - ((fun z => H (x i,z)) ∘ (fun Y => Y j)) -
        ((fun z => H (x j,z)) ∘ (fun Y => Y i))) + H ∘ (fun Y => (Y i,Y j)) := by
    funext y
    simp only [delta,Pi.add_apply,Pi.sub_apply,Function.comp_apply,hc.symmetry (y i) (x j)]
  rw [hs]
  refine ⟨((hk.sub hu).sub hv).add hw,?_⟩
  rw [integral_add' ((hk.sub hu).sub hv) hw,integral_sub' (hk.sub hu) hv,integral_sub' hk hu]
  have he (k l : Fin n) : (∫ Y, ((fun z => H (x k,z)) ∘ fun Y => Y l) Y ∂law μ n) = 0 :=
    (pull_integral (eval_law μ l) (hr k).1).trans (hr k).2
  have hl : (∫ Y, (H ∘ fun X => (X i,X j)) Y ∂law μ n) = 0 :=
    (pull_integral (pair_law hij μ) hi).trans (hc.mean_zero hi)
  rw [he,he,hl]
  simp

theorem Centered.double_mean (hc : Centered μ H) (hi : Integrable H (μ.prod μ))
    (n N : ℕ) :
    ∀ᵐ x ∂law μ n, Integrable (fun y => doubleStat N H (x,y)) (law μ n) ∧
    (∫ y, doubleStat N H (x,y) ∂law μ n) = stat N H x := by
  have hu := hi.prod_right_ae.and hc.row
  filter_upwards [ae_all_iff.mpr (fun i : Fin n =>
    (eval_law μ i).quasiMeasurePreserving.ae hu)] with x hx
  have hv (e : Fin n × Fin n) (h : e ∈ edges n) :=
    hc.delta_mean hi (x := x) hx (mem_edges.mp h).ne
  simp only [doubleStat,stat,pairSum,← sum_edges]
  have hh (e) (he : e ∈ edges n) := (hv e he).1
  refine ⟨(integrable_finset_sum (edges n) hh).const_mul _,?_⟩
  rw [integral_const_mul,integral_finset_sum (edges n) hh]
  exact congrArg _ (sum_congr rfl fun e he => (hv e he).2)

end FengWangKac.Boltzmann.Sums
