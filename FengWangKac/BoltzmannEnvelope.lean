import FengWangKac.BoltzmannCutoffFlow
import FengWangKac.BoltzmannDominated
import FengWangKac.BoltzmannParticleDuality
import FengWangKac.BoltzmannPositive

/-! # Envelopes that depend only on conserved quantities -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j : Fin n} {W W' : Rate} {L M : ℝ}
variable {F G : Configuration n → ℝ} {x y : State n} {t : ℝ}
variable {b : Angular} {γ ε δ : ℝ}

/-- An integrable L² upper bound depending on the joint invariants. -/
structure Envelope (y : State n) : Prop where
  integrable : Integrable y
  radial : ∃ g : Velocity × ℝ → ℝ, ⇑y =ᵐ[volume] g ∘ momentumEnergy

namespace Envelope

theorem energy (hy : Envelope y) (hn : 2 ≤ n) (hw : W.pair.Bounded L) :
    (particleForm hn hw).energy y = 0 := by
  obtain ⟨g,hg⟩ := hy.radial
  have hm := (Lp.memLp y).ae_eq hg
  have he : hm.toLp _ = y := Lp.ext (hm.coeFn_toLp.trans hg.symm)
  exact he ▸ invariant_energy hn hw hm

theorem integrable_of_mem (hy : Envelope y) (hx : x ∈ Icc 0 y) : Integrable x := by
  refine hy.integrable.mono' (Lp.memLp x).1 ?_
  filter_upwards [(Lp.coeFn_nonneg _).mpr hx.1,(Lp.coeFn_le _ _).mpr hx.2] with V h₁ h₂
  exact (Real.norm_of_nonneg h₁).trans_le h₂

theorem flow_mem (hy : Envelope y) (hn : 2 ≤ n) (hw : W.pair.Bounded L)
    (ht : 0 ≤ t) (hx : x ∈ Icc 0 y) : (particleForm hn hw).flow t x ∈ Icc 0 y :=
  ⟨Form.positive_flow (particle_abs hn hw) ht hx.1,
    Form.barrier (particle_abs hn hw) ht (hy.energy hn hw) hx.2⟩

theorem cutoff_mem (hy : Envelope y) (hn : 2 ≤ n) (hb : b.Folded) (hγ : γ ≤ 0)
    (ε : ℝ) (ht : 0 ≤ t) (hx : x ∈ Icc 0 y) :
    (regularized hn hb hγ ε).flow t x ∈ Icc 0 y :=
  hy.flow_mem hn (cutoff_frequency hb hγ (radius ε).property.1 (radius ε).property.2) ht hx

theorem evolution_mem (hy : Envelope y) (hn : 2 ≤ n) (hb : b.Folded) (hγ : γ ≤ 0)
    (ht : 0 ≤ t) (hx : x ∈ Icc 0 y) : evolution hn hb hγ t x ∈ Icc 0 y :=
  isClosed_Icc.mem_of_tendsto (strong_limit hn hb hγ ht x)
    (Eventually.of_forall fun ε => hy.cutoff_mem hn hb hγ ε ht hx)

theorem l1_limit (hy : Envelope y) (hn : 2 ≤ n) (hb : b.Folded) (hγ : γ ≤ 0)
    (ht : 0 ≤ t) (hx : x ∈ Icc 0 y) :
    Tendsto (fun ε => ∫ V, |(regularized hn hb hγ ε).flow t x V - evolution hn hb hγ t x V|)
      (𝓝[>] (0:ℝ)) (𝓝 0) :=
  dominated_l1 (strong_limit hn hb hγ ht x) hy.integrable
    (Eventually.of_forall fun ε => hy.cutoff_mem hn hb hγ ε ht hx)
    (hy.evolution_mem hn hb hγ ht hx)

end Envelope
end FengWangKac.Boltzmann
