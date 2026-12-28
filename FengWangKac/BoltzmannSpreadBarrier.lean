import FengWangKac.BoltzmannSpreadComparison

/-! # From a lower bound on retained gain to a lasting lower bound on a ball -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Spread
open LongTime Decay
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {z y : Velocity} {U : Frame} {X₀ : Spin} {κ η d₀ ρ : ℝ} {j₀ k₀ : ℕ}

theorem Force.lasting (h : Force b γ u s R m (m/δ))
    (hu : Regular b γ u) (hb : b.Folded) (hγ : VerySoft γ)
    (hs : 0 < s) (hR : 1 ≤ R) (hm : 0 ≤ m) (hδ : 0 < δ)
    (ht : s+δ ≤ t) (v : Velocity) : m * cap R v ≤ u t v := by
  let H := fun x : ℝ => m/δ * (x-s)
  have hh : H (s+δ) = m := by
    simp only [H,add_sub_cancel_left]
    exact div_mul_cancel₀ m hδ.ne'
  have hi (w : Velocity) : m * cap R w ≤ u (s+δ) w := by
    nth_rw 1 [← hh]
    refine comparison hu hb hγ hs (by linarith) hR (div_nonneg hm hδ.le) le_rfl
      (fun x => ?_) (fun x hx => ?_) (fun z => ?_) h w
    · simpa using (((hasDerivAt_id' x).sub_const s).const_mul (m/δ))
    · exact ⟨mul_nonneg (div_nonneg hm hδ.le) (sub_nonneg.mpr hx.1),
        (mul_le_mul_of_nonneg_left (sub_le_sub hx.2 (le_refl s)) (div_nonneg hm hδ.le)).trans_eq hh⟩
    · simpa [H] using ((hu.density hs.le).pos z).le
  exact comparison (H := fun _ => m) hu hb hγ (add_pos hs hδ) ht hR le_rfl
    (div_nonneg hm hδ.le) (fun x => hasDerivAt_const x m)
    (fun _ _ => ⟨hm,le_rfl⟩) hi (fun x hx => h x (by linarith)) v

theorem barrier (hu : Regular b γ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hγ : VerySoft γ) (hB : CubicBound u B) (hs : 1 ≤ s) (hR : 1 ≤ R)
    (hm : 0 ≤ m) (hδ : 0 < δ) (hη : 0 < η) (he : η ≤ 1/4) (hr : 0 ≤ r)
    (hcost : m/δ + basePrice b B*m < angularDensity l ν₀ * η * r / 4)
    (hg : ∀ t, s ≤ t → ∀ v, ‖v‖ < R → ∀ d ∈ Icc 0 m, Gain γ (u t) v d η r)
    (ht : s+δ ≤ t) (v : Velocity) : m * cap R v ≤ u t v := by
  suffices h : Force b γ u s R m (m/δ) from
    h.lasting hu hb.folded hγ (by linarith) hR hm hδ ht v
  intro x hx w hw d hd hc
  have ht' := hs.trans hx
  obtain ⟨c,C,a,A,L,hf⟩ := hu.slice (by linarith : 0 ≤ x)
  have ho := hc.collision hf hb hγ (hB x ht') hη he hr (hg x hx w hw d hd)
  have hp := basePrice_nonneg b (cubic_nonneg (background hf) (hB x ht'))
  linarith only [hcost,ho,mul_le_mul_of_nonneg_left hd.2 hp]

end Spread

end FengWangKac.Boltzmann
