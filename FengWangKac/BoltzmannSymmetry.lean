import FengWangKac.BoltzmannFormSymmetry
import FengWangKac.BoltzmannParticleDuality
import FengWangKac.BoltzmannCutoffFlow
import FengWangKac.Exchangeable

/-! # Exchangeability of the cutoff and limiting particle densities -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j : Fin n} {W W' : Rate} {L M : ℝ}
variable {F G : Configuration n → ℝ} {x y : State n} {t : ℝ}
variable {b : Angular} {γ ε δ : ℝ}

variable {ρ : Equiv.Perm (Fin n)}

def perm (ρ : Equiv.Perm (Fin n)) : State n →ₗᵢ[ℝ] State n :=
  Lp.compMeasurePreservingₗᵢ ℝ (relabel ρ) (relabel_measurePreserving ρ)

theorem perm_ae (ρ : Equiv.Perm (Fin n)) (x : State n) :
    ⇑(perm ρ x) =ᵐ[volume] ⇑x ∘ relabel ρ :=
  Lp.coeFn_compMeasurePreserving x (relabel_measurePreserving ρ)

theorem exchangeable_iff (x : State n) :
    ExchangeableDensity x ↔ ∀ ρ, perm ρ x = x := by
  constructor
  · exact fun h ρ => Lp.ext ((perm_ae ρ x).trans (h ρ))
  intro h ρ
  have he := perm_ae ρ x
  rw [h ρ] at he
  exact he.symm

theorem perm_energy (hn : 2 ≤ n) (hw : W.pair.Bounded L) (ρ : Equiv.Perm (Fin n))
    (x : State n) :
    (particleForm hn hw).energy (perm ρ x) = (particleForm hn hw).energy x := by
  have hm := (Lp.memLp x).comp_measurePreserving (relabel_measurePreserving ρ)
  have hp : perm ρ x = hm.toLp _ := Lp.ext ((perm_ae ρ x).trans hm.coeFn_toLp.symm)
  have he : (particleForm hn hw).energy x = -(∫ V, x V * master W x V) := by
    simpa only [Lp.toLp_coeFn,Form.energy] using
      particle_duality hn hw (Lp.memLp x) (Lp.memLp x)
  rw [he,hp,Form.energy,particle_duality hn hw hm hm,
    ← (relabel_measurePreserving ρ).integral_comp' (fun V => x V * master W x V)]
  simp only [Function.comp_apply,relabel_apply,master_permute]
  rfl

theorem flow_exchangeable (hn : 2 ≤ n) (hw : W.pair.Bounded L) (ht : 0 ≤ t)
    (hx : ExchangeableDensity x) : ExchangeableDensity ((particleForm hn hw).flow t x) :=
  (exchangeable_iff _).mpr fun ρ =>
    Form.flow_symmetry (perm ρ) (fun z => (perm_energy hn hw ρ z).le)
      ht ((exchangeable_iff x).mp hx ρ)

theorem cutoff_exchangeable (hn : 2 ≤ n) (hb : b.Folded) (hγ : γ ≤ 0) (ε : ℝ)
    (ht : 0 ≤ t) (hx : ExchangeableDensity x) :
    ExchangeableDensity ((regularized hn hb hγ ε).flow t x) :=
  flow_exchangeable hn (cutoff_frequency hb hγ (radius ε).property.1
    (radius ε).property.2) ht hx

theorem evolution_exchangeable (hn : 2 ≤ n) (hb : b.Folded) (hγ : γ ≤ 0)
    (ht : 0 ≤ t) (hx : ExchangeableDensity x) :
    ExchangeableDensity (evolution hn hb hγ t x) := by
  apply (exchangeable_iff _).mpr
  intro ρ
  have hh := strong_limit hn hb hγ ht x
  refine tendsto_nhds_unique_of_eventuallyEq
    (((perm ρ).continuous.tendsto _).comp hh) hh ?_
  exact Eventually.of_forall fun ε =>
    (exchangeable_iff _).mp (cutoff_exchangeable hn hb hγ ε ht hx) ρ

end FengWangKac.Boltzmann
