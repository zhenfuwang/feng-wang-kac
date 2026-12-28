import FengWangKac.BoltzmannAppendixJetTransfer

/-! # The finite angular evolution with a strictly positive tail in physical variables -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
namespace Regularized
open Higher HigherBernstein Bernstein Decay
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x₀ y₀ z ξ η : Velocity} {h h₀ g₀ f₀ : Velocity → ℝ}
variable {D' U U' V₀ B' σ₀ σ₁ α₀ L₀ L₁ L₂ R₀ t₀ T₀ : ℝ}
variable {k₀ m₀ j₀ : ℕ} {u₀ : ℝ → Velocity → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ} {rates : ℕ → Rate}
variable {stops : ℕ → ℝ} {φ : ℕ → ℕ}
variable {ρ : Measure ℝ} {Λ Λ₀ P₀ : ℝ} {P : Velocity → ℝ} {I : Word} {j₁ j₂ : Fin 3}

def normalized (s : ℝ) (u : ℝ → Velocity → ℝ) (t : ℝ) := quotient s (u t)

theorem normalized_dressed (hs : 0 < s) (q : ℝ → Velocity → ℝ) :
    normalized s (fun t => dressed (width s) (q t)) = q := by
  funext t v
  rw [normalized,quotient,profile_dressed hs,inv_mul_cancel_left₀ (unitScale_pos hs).ne']

theorem recover (hs : 0 < s) (u : ℝ → Velocity → ℝ) :
    (fun t => dressed (width s) (normalized s u t)) = u :=
  funext fun t => dressed_quotient hs (u t)

structure Orbit (b : Angular) (γ : ℝ) (u : ℝ → Velocity → ℝ) (T s : ℝ) : Prop where
  cutoff : b.Cutoff
  soft : VerySoft γ
  parameter : 0 < s
  mass : ∫ v, u 0 v = 1
  control : ∃ K L R, Segment (angleMeasure b) γ (width s) (normalized s u) T K L R
  lower : ∃ c > 0, ∀ t ∈ Icc (0:ℝ) T, ∀ v, c*tail 8 v ≤ normalized s u t v

namespace Orbit

theorem time (h : Orbit b γ u T s) : 0 ≤ T := by
  obtain ⟨_,_,_,hg⟩ := h.control
  exact hg.time

theorem restrict (h : Orbit b γ u T s) (ht : t ∈ Icc (0:ℝ) T) : Orbit b γ u t s := by
  obtain ⟨K,L,R,hg⟩ := h.control
  obtain ⟨c,hc,hl⟩ := h.lower
  exact ⟨h.cutoff,h.soft,h.parameter,h.mass,⟨K,L,R,hg.restrict ht⟩,c,hc,
    fun _ hr => hl _ (Icc_subset_Icc_right ht.2 hr)⟩

theorem equation (h : Orbit b γ u T s) :
    Evolves u (fun t => Q (full b γ) (u t) (u t)) T := by
  obtain ⟨K,L,R,hg⟩ := h.control
  obtain ⟨Λ,hp⟩ := maxwell_bounds (width_pos h.parameter)
  have he := hg.physical h.cutoff h.soft hp
  simpa only [normalized,dressed_quotient h.parameter] using he

theorem moments (h : Orbit b γ u T s) (ht : t ∈ Icc (0:ℝ) T) : SameMoments (u t) (u 0) := by
  obtain ⟨K,L,R,hg⟩ := h.control
  obtain ⟨Λ,hp⟩ := maxwell_bounds (width_pos h.parameter)
  simpa only [normalized,dressed_quotient h.parameter] using hg.moments h.cutoff h.soft hp ht

theorem positive (h : Orbit b γ u T s) (ht : t ∈ Icc (0:ℝ) T) (v : Velocity) :
    0 < u t v := by
  obtain ⟨c,hc,hl⟩ := h.lower
  have hh := (mul_pos hc (tail_pos _ _)).trans_le (hl t ht v)
  exact (congrFun (dressed_quotient h.parameter (u t)) v) ▸
    (show 0 < dressed (width s) (quotient s (u t)) v from
      mul_pos ((thermal_density (width_pos h.parameter) 0).pos v) hh)

theorem density (h : Orbit b γ u T s) (ht : t ∈ Icc (0:ℝ) T) : PositiveDensity (u t) :=
  ⟨h.positive ht,(h.moments ht).mass.trans h.mass⟩

theorem smooth (h : Orbit b γ u T s) (ht : t ∈ Icc (0:ℝ) T) : ContDiff ℝ 2 (u t) := by
  obtain ⟨_,_,_,hg⟩ := h.control
  obtain ⟨_,hp⟩ := maxwell_bounds (width_pos h.parameter)
  have he : ContDiff ℝ 2 (dressed (width s) (normalized s u t)) :=
    hp.base.smooth.mul (by simpa using (hg.guard t ht).smooth)
  rwa [normalized,dressed_quotient h.parameter] at he

end Orbit

end Regularized
end Appendix

end FengWangKac.Boltzmann
