import FengWangKac.BoltzmannHSLwcCut

/-! # Identifying the one-pair form resolvent in configuration space -/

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

private theorem pairing_toLp (hf : MemLp F 2 volume) (y : State n) :
    ⟪hf.toLp F,y⟫_ℝ = ∫ V, F V * y V := by
  rw [pairing]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with V h
  rw [h]

theorem jump_solution {W : Rate} (hw : W.pair.Bounded L)
    (hij : i ≠ j) (hh : 0 ≤ h) (hf : MemLp F 2 volume) (hg : MemLp G 2 volume)
    (he : ∀ V, G V - h * Boltzmann.step W i j G V = F V) :
    (component hw i j).resolvent hh (hf.toLp F) = hg.toLp G := by
  rw [component_eq hw hij]
  apply Form.step_unique
  apply ext_inner_right ℝ
  intro y
  have hw' := Rate.bounded_particle hij hw
  have hd := hw'.duality hg (Lp.memLp y)
  rw [Lp.toLp_coeFn] at hd
  rw [inner_add_left,real_inner_smul_left,hd,pairing_toLp,pairing_toLp,mul_neg,
    ← sub_eq_add_neg,← integral_const_mul,← integral_sub (f := fun V => G V * y V) (hg.integrable_mul (Lp.memLp y))
      ((hw'.integrable_test hg (Lp.memLp y)).const_mul h)]
  refine integral_congr_ae ?_
  filter_upwards with V
  rw [← he V,step_eq _ hij]
  ring

theorem single_cut (hb : b.Folded) (hγ : γ ≤ 0) (hh : 0 < h) (hij : i ≠ j)
    (hf : ContDiff ℝ 2 F) (hc : HasCompactSupport F) (ha : Away i j F)
    (hi : MemLp F 2 volume) : ∀ᶠ ε in 𝓝[>] (0:ℝ),
    ⇑((single hb hγ i j (OrderDual.toDual (radius ε))).resolvent hh.le (hi.toLp F)) =ᵐ[volume]
      response (finite (angleCut b ε)) h γ i j hf.continuous := by
  filter_upwards [eventually_good_cut hb,cutoff_step hb hh γ hij hf.continuous ha] with ε he hq
  have hg : MemLp (response (finite (angleCut b ε)) h γ i j hf.continuous) 2 volume :=
    (response_smooth (finite_resolvent he.cutoff) hh γ hij hf ha).continuous.memLp_of_hasCompactSupport
      (response_support _ _ _ hij _ hc)
  have hr := jump_solution (cutoff_frequency hb hγ he.range.1 he.range.2) hij hh.le hi hg hq
  rw [radius,dif_pos he.range]
  change ⇑((component (cutoff_frequency hb hγ he.range.1 he.range.2) i j).resolvent
      hh.le (hi.toLp F)) =ᵐ[volume] _
  rw [hr]
  exact hg.coeFn_toLp

local instance : Nonempty CutoffRadiusᵒᵈ := ⟨OrderDual.toDual (radius 1)⟩

theorem single_eq_response (hb : First b) (hγ : γ ≤ 0) (hh : 0 < h) (hij : i ≠ j)
    (hf : ContDiff ℝ 2 F) (hc : HasCompactSupport F) (ha : Away i j F)
    (hi : MemLp F 2 volume) :
    ⇑(step (single hb.folded hγ i j) hh.le (hi.toLp F)) =ᵐ[volume]
      response (fullStep b) h γ i j hf.continuous := by
  obtain ⟨p,hp⟩ := exists_seq_tendsto (𝓝[>] (0:ℝ))
  have ht := (step_limit (single_increasing hb.folded hγ hij) hh.le
    (hi.toLp F)).comp (radius_limit.comp hp)
  obtain ⟨q,hq,hz⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  have hu := hp.comp hq.tendsto_atTop
  let X ε := (single hb.folded hγ i j (OrderDual.toDual (radius ε))).resolvent hh.le (hi.toLp F)
  let G ε := response (finite (angleCut b ε)) h γ i j hf.continuous
  have h₁ : ∀ᵐ V ∂volume, ∀ k : ℕ, (⇑(X (p (q k))) =ᵐ[volume] G (p (q k))) →
      X (p (q k)) V = G (p (q k)) V := by
    refine ae_all_iff.mpr fun k => ?_
    by_cases hk : ⇑(X (p (q k))) =ᵐ[volume] G (p (q k))
    · exact hk.mono fun _ h _ => h
    exact ae_of_all _ fun _ h => False.elim (hk h)
  filter_upwards [hz,h₁] with V hv hw
  refine tendsto_nhds_unique_of_eventuallyEq hv
    ((response_limit hb hh γ i j hf.continuous V).comp hu) ?_
  filter_upwards [hu.eventually (single_cut hb.folded hγ hh hij hf hc ha hi)] with m hm
  exact hw m hm

end ParticleFI
end FengWangKac.Boltzmann
