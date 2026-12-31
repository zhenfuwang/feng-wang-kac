import FengWangKac.BoltzmannHSUxComparison
import FengWangKac.BoltzmannLongCompact

/-! # Duality and the two endpoints of the backward comparison -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology InnerProductSpace

namespace FengWangKac.Boltzmann.Continuation.Fluctuation
open Viscosity Viscosity.StrongLimit JointEntropyPair Sharp Sharp.Rosenthal Sums Appendix LongTime

variable {c C a A L B K M R U T t s d δ ε τ γ l D ν₀ κ η ρ θ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n m r k j : ℕ} {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {W W' : Rate} {V : Configuration n} {F G : Configuration n → ℝ}
variable {p : Pair} {x : Event} {Z : ℝ → ℝ}
variable {B₀ : Terminal n}

theorem flow_adjoint (A : Form (State n)) (T : ℝ) (x y : State n) :
    ⟪x,A.flow T y⟫_ℝ = ⟪A.flow T x,y⟫_ℝ := by
  have hh (s : ℝ) : HasDerivAt (fun r => ⟪A.flow r x,A.flow (T-r) y⟫_ℝ) 0 s := by
    have hd := (A.derivative x s).inner ℝ ((A.derivative y (T-s)).scomp s
      ((hasDerivAt_const s T).sub (hasDerivAt_id' s)))
    simpa only [Function.comp_def,zero_sub,neg_smul,one_smul,neg_neg,inner_neg_left,A.symm,
      neg_add_cancel,add_neg_cancel] using hd
  have he := is_const_of_deriv_eq_zero (fun s => (hh s).differentiableAt)
    (fun s => (hh s).deriv) 0 T
  simpa only [sub_zero,sub_self,Form.flow_zero] using he

theorem final_walk (hn : 2 ≤ n) (S : Scheme b γ f) (B₀ : Terminal n)
    (hi : Integrable (u T)) (j : ℕ) :
    walk S B₀ j u T T = ∫ V, tensorDensity (u T) V * B₀.test V := by
  rw [walk,dif_pos hn,probe_eq _ _ _ hi,backward,sub_self,Form.flow_zero]

theorem initial_walk (h : S.Limit φ u) (hf : LogSlice f c C a A L)
    (hn : 2 ≤ n) (B₀ : Terminal n) (T : ℝ) (j : ℕ) :
    walk S B₀ j u T 0 =
      ⟪(regularized hn S.base.folded S.soft.nonpos (fraction j)).flow T
        (hf.datum.initial n),B₀.test⟫_ℝ := by
  have he := (fraction_range j).2.trans (by linarith [Real.two_le_pi] : (1:ℝ) ≤ π/2)
  rw [walk,dif_pos hn,probe_eq _ _ _ (h.density 0 le_rfl).integrable,
    regularized_eq hn S.base.folded S.soft.nonpos (fraction_range j).1 he,
    ← flow_adjoint,pairing,backward,sub_zero,h.initial]
  exact integral_congr_ae ((hf.datum.initial_ae n).mono fun V hv =>
    congrArg (· * (particleForm hn (approximate_bounded S.base.folded S.soft j)).flow T
      B₀.test V) hv.symm)

theorem initial_walk_limit (h : S.Limit φ u) (hf : LogSlice f c C a A L)
    (hn : 2 ≤ n) (B₀ : Terminal n) (hT : 0 ≤ T) :
    Tendsto (fun j => walk S B₀ j u T 0) atTop
      (𝓝 ⟪particles hf S.base.folded S.soft n T,B₀.test⟫_ℝ) := by
  have h₀ : Tendsto fraction atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨fraction_limit,Eventually.of_forall fun j => (fraction_range j).1⟩
  have hh := (strong_limit hn S.base.folded S.soft.nonpos hT (hf.datum.initial n)).comp h₀
  simp only [initial_walk h hf hn,particles,dif_pos hn]
  exact hh.inner tendsto_const_nhds

theorem index_exists (h : S.Limit φ u) (hf : LogSlice f c C a A L)
    (B₀ : ∀ n, Terminal n) (hT : 0 ≤ T) :
    ∃ j : ℕ → ℕ, (Tendsto (fun n => n * ((∫ s in Ioc 0 T,
      discrepancy (full b γ) (approximate b γ (j n)) (u s)) / 2)) atTop (𝓝 0)) ∧
      Tendsto (fun n => walk S (B₀ n) (j n) u T 0 -
        ⟪particles hf S.base.folded S.soft n T,(B₀ n).test⟫_ℝ) atTop (𝓝 0) := by
  let G := fun (n j : ℕ) => n * ((∫ s in Ioc 0 T,
    discrepancy (full b γ) (approximate b γ j) (u s)) / 2)
  let E := fun (n j : ℕ) => walk S (B₀ n) j u T 0 -
      ⟪particles hf S.base.folded S.soft n T,(B₀ n).test⟫_ℝ
  have hh (n : ℕ) : ∃ j, 2 ≤ n → ‖G n j‖ ≤ fraction n ∧ ‖E n j‖ ≤ fraction n := by
    by_cases hn : 2 ≤ n
    · have hg : Tendsto (G n) atTop (𝓝 0) := by
        simpa only [zero_div,mul_zero] using (((accumulated_gap h T).div_const 2).const_mul (n:ℝ))
      have he : Tendsto (E n) atTop (𝓝 0) := by
        simpa only [sub_self] using ((initial_walk_limit h hf hn (B₀ n) hT).sub_const
          ⟪particles hf S.base.folded S.soft n T,(B₀ n).test⟫_ℝ)
      have hp := (fraction_range n).1
      obtain ⟨j,hj,hj'⟩ := ((hg.norm.eventually (gt_mem_nhds (by simpa using hp :
          ‖(0:ℝ)‖ < fraction n))).and
        (he.norm.eventually (gt_mem_nhds (by simpa using hp : ‖(0:ℝ)‖ < fraction n)))).exists
      exact ⟨j,fun _ => ⟨hj.le,hj'.le⟩⟩
    exact ⟨0,fun h => (hn h).elim⟩
  choose j hj using hh
  exact ⟨j,squeeze_zero_norm' ((eventually_ge_atTop 2).mono fun n hn => (hj n hn).1)
    fraction_limit,squeeze_zero_norm' ((eventually_ge_atTop 2).mono fun n hn => (hj n hn).2)
    fraction_limit⟩

theorem physical_transfer (h : S.Limit φ u) (hf : LogSlice f c C a A L)
    (hp : ∀ t ≥ 0, PositiveDensity (u t)) (hT : 0 < T)
    (he : Envelope (full b γ) u T Z) (B₀ : ∀ n, Terminal n)
    (hb : Tendsto (fun n => ∫ V, tensorDensity (u T) V * (B₀ n).test V) atTop (𝓝 0)) :
    Tendsto (fun n => ⟪particles hf S.base.folded S.soft n T,(B₀ n).test⟫_ℝ) atTop (𝓝 0) := by
  obtain ⟨j,hj,hj'⟩ := index_exists h hf B₀ hT.le
  have ht : Tendsto (fun n => walk S (B₀ n) (j n) u T T) atTop (𝓝 0) :=
    hb.congr' ((eventually_ge_atTop 2).mono fun n hn =>
      (final_walk hn S (B₀ n) (hp T hT.le).integrable (j n)).symm)
  have hh := (transfer h hp hT he B₀ j hj ht).sub hj'
  simpa only [sub_sub_cancel,sub_zero] using hh

end FengWangKac.Boltzmann.Continuation.Fluctuation
