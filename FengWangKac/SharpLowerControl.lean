import FengWangKac.SharpLowerOrigin
import FengWangKac.SharpWeakEntropy
import FengWangKac.LandauMoments
import FengWangKac.InitialParticleFisher

/-! # Constructing the uniform short-time bounds from the original hypotheses -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ContDiff Topology InnerProductSpace
namespace FengWangKac.Sharp.Lower

variable {n k : ℕ} {F G X Y : Configuration n → ℝ} {a B C D M : ℝ}
open Rosenthal Ghost
variable {r : ℕ} {p l L : ℝ} {f : Velocity → ℝ}
open DualFlux
variable {A : Velocity →L[ℝ] Velocity}
variable {d c : ℝ} {P : ℝ → Configuration n → ℝ} {t T : ℝ} {u : ℝ → Velocity → ℝ}
variable {U H : ℝ}
variable {Y₂ Z₂ : Configuration 2 → ℝ} {K : Velocity × Velocity → ℝ}
  {i j : Fin n} {J : ℝ}
variable {b : InitialBounds} {σ : ℝ → Velocity → DiffusionFrame}

theorem control (hi : InitialDensity b (u 0)) (hf : IsClassicalLandauSolution u σ)
    (hs : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ)) (hu : LocallyBoundedLandau u) :
    ∃ l L D p M J, Control l L D p M J u := by
  obtain ⟨l,hl,L,hL,G,hG,H,hH,hr⟩ := reference_of_original b
  have hd := hr u σ hi hf hs hu
  obtain ⟨_,hc⟩ := LandauUpperTrace.classical_inputs b
  obtain ⟨D,p,M,hw⟩ := window hG.le hH.le zero_le_one hd
    (hc u (hf.upper_trace hi hs hu)).momentum hf.continuous hs
  obtain ⟨_,_,_,_,C,_,he⟩ := weak_entropy_with_initial_bound b
  obtain ⟨B,_,hb⟩ := First.cutoff_bound
  let I := √(Cross.profileCost l L G)
  refine ⟨l,L,D,p,M,hardyCost I B,hw,by unfold hardyCost; positivity,?_,?_,hf.continuous⟩
  · intro s
    have h := Cross.uniform_particle hl hL (hd.profile 0 le_rfl) hi.contDiff_one
      (hd.flux 0 le_rfl) s.pos s.weak s.initial s.time.1
    exact pair_hardy (s.weak.integrable s.time.1) (s.weak.nonneg _ s.time.1)
      (s.weak.mass _ s.time.1) h hb
  · apply small_entropy (b := C)
    intro s
    exact ⟨(hw.bounds s.pos s.P s.weak s.initial s.t s.time).law.pair.totalEntropy_nonneg,
      (he s.pos u σ s.P hi hf hs hu s.weak s.initial s.t s.time.1).2 s.time.2⟩

end FengWangKac.Sharp.Lower
