import FengWangKac.BoltzmannBand
import FengWangKac.BoltzmannJumpEntropy
import FengWangKac.Entropy
import FengWangKac.BoltzmannPairForm

/-! # The relative entropy chain rule for two moving densities on a fixed region -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann

variable {n : ℕ} {i j : Fin n} {W W' : Rate} {L M : ℝ}
variable {F G : Configuration n → ℝ} {x y : State n} {t : ℝ}
variable {b : Angular} {γ ε δ : ℝ}
variable {f : Velocity → ℝ} {a C : ℝ}
variable {S : Set (Configuration n)} {d R : ℝ} {X Y : ℝ → State n}
  {U : ℝ → Configuration n → ℝ}

def localLog (S : Set (Configuration n)) (G : Configuration n → ℝ) :=
  S.indicator (fun V => log (G V))

theorem log_ratio_ae (hx : Band volume S d M F) (hg : ∀ V, 0 < G V) :
    (fun V => log (F V) - localLog S G V) =ᵐ[volume] fun V => log (likelihood F G V) := by
  filter_upwards [hx.bounds] with V hv
  by_cases hs : V ∈ S
  · have hp := hx.floor.trans_le (hv.1 hs).1
    rw [localLog,indicator_of_mem hs,likelihood,log_div hp.ne' (hg V).ne']
  simp only [localLog,indicator_of_notMem hs,hv.2 hs,likelihood,zero_div,sub_zero]

theorem relative_decomposition (hs : MeasurableSet S) (hi : volume S ≠ ⊤)
    (hx : Band volume S d M x) (hg : ∀ V, 0 < G V) (hy : ⇑y =ᵐ[volume] localLog S G) :
    (∫ V, entropyDensity x G V) = functional x + (∫ V, x V) - ⟪x,y⟫_ℝ := by
  have hp := hx.primitive_integrable hs hi
  have hm := hx.integrable hs hi
  have hxy : Integrable (fun V => x V * y V) :=
    (Lp.memLp x).integrable_mul (Lp.memLp y)
  rw [functional,pairing,← integral_add hp hm,← integral_sub (hp.add'' hm) hxy]
  apply integral_congr_ae
  filter_upwards [log_ratio_ae hx hg,hy] with V he hv
  change x V * log (likelihood (⇑x) G V) = _
  rw [← he,hv,primitive]
  ring

theorem relative_chain (hs : MeasurableSet S) (hi : volume S ≠ ⊤)
    (hX : HasDerivAt X x t) (hY : HasDerivAt Y y t)
    (hx : ∀ᶠ s in 𝓝 t, Band volume S d M (X s))
    (hm : ∀ᶠ s in 𝓝 t, (∫ V, X s V) = (∫ V, X t V))
    (hg : ∀ᶠ s in 𝓝 t, ∀ V, 0 < U s V)
    (hy : ∀ᶠ s in 𝓝 t, ⇑(Y s) =ᵐ[volume] localLog S (U s)) :
    ∃ v : State n, (⇑v =ᵐ[volume] fun V => log (likelihood (X t) (U t) V)) ∧
      HasDerivAt (fun s => normalizedEntropy (X s) (U s))
        ((n:ℝ)⁻¹ * (⟪x,v⟫_ℝ - ⟪X t,y⟫_ℝ)) t := by
  have ht := hx.self_of_nhds
  let z := (ht.log_memLp hs hi).toLp _
  have hz : ⇑z =ᵐ[volume] fun V => log (X t V) := (ht.log_memLp hs hi).coeFn_toLp
  have he := log_ratio_ae ht hg.self_of_nhds
  refine ⟨z - Y t,?_,?_⟩
  · exact ((Lp.coeFn_sub z (Y t)).trans (hz.sub hy.self_of_nhds)).trans he
  have hd := functional_derivative ht.floor hX
    (hx.mono fun _ ha => ha.primitive_integrable hs hi) hz
    (hx.mono fun _ ha => ht.compare ha)
  have hd' := ((hd.add_const (∫ V, X t V)).sub (hX.inner ℝ hY)).const_mul (n:ℝ)⁻¹
  rw [inner_sub_right,show ⟪x,z⟫_ℝ - ⟪x,Y t⟫_ℝ - ⟪X t,y⟫_ℝ =
    ⟪x,z⟫_ℝ - (⟪X t,y⟫_ℝ + ⟪x,Y t⟫_ℝ) by ring]
  refine hd'.congr_of_eventuallyEq ?_
  filter_upwards [hx,hm,hg,hy] with s hf h₁ h₂ h₃
  simp only [normalizedEntropy,relative_decomposition hs hi hf h₂ h₃,h₁,Pi.sub_apply]

end FengWangKac.Boltzmann
