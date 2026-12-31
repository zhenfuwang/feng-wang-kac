import FengWangKac.BoltzmannHSUxGap

/-! # Propagation of negligible tests for sufficiently accurate cutoff flows -/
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
def walk (S : Scheme b γ f) (B₀ : Terminal n) (j : ℕ) (u : ℝ → Velocity → ℝ)
    (T : ℝ) : ℝ → ℝ :=
  if hn : 2 ≤ n then probe B₀ hn (approximate_bounded S.base.folded S.soft j) u T
  else fun _ => 0

def clockRate (Z : ℝ → ℝ) (t : ℝ) := cutoff 1 (Z t)

theorem clock_eq (Z : ℝ → ℝ) (t : ℝ) (r : ℕ) :
    cutoff r (Z t) = r * clockRate Z t := by
  unfold clockRate cutoff
  push_cast
  ring

theorem time_interior (T : ℝ) : ∀ᵐ t ∂volume.restrict (Ioc 0 T), t ∈ Ioo 0 T := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  exact ae_restrict_mem measurableSet_Ioo

theorem walk_chain (h : S.Limit φ u) (hp : ∀ t ≥ 0, PositiveDensity (u t))
    (hT : 0 < T) (he : Envelope (full b γ) u T Z) (hn : 2 ≤ n) (B₀ : Terminal n)
    (j r : ℕ) :
    Chain (walk S B₀ j u T) (accumulated (clockRate Z)) T r
      ((∫ s in Ioc 0 T, penalty (full b γ) n r (u s) (Z s)) +
        n * ((∫ s in Ioc 0 T, discrepancy (full b γ) (approximate b γ j) (u s)) / 2) +
        r * accumulated (clockRate Z) T * (1/4)^r) := by
  let hw := approximate_bounded S.base.folded S.soft j
  let P := fun s => remainderCost (full b γ) (approximate b γ j) n r (u s) (Z s)
  have hg := (gap_integrable h T (approximate_le b γ j))
  have ht := he.price_integrable h hp hn r
  have hi : IntegrableOn P (Ioc 0 T) :=
    Integrable.add ht ((Integrable.div_const hg 2).const_mul _)
  have ha : accumulated P T = (∫ s in Ioc 0 T, penalty (full b γ) n r (u s) (Z s)) +
      n * ((∫ s in Ioc 0 T, discrepancy (full b γ) (approximate b γ j) (u s)) / 2) := by
    rw [accumulated]
    unfold P remainderCost
    rw [integral_add ht ((Integrable.div_const hg _).const_mul _),integral_const_mul,integral_div]
  rw [walk,dif_pos hn,← ha]
  refine transport_chain (probe_continuous B₀ hn hw h T) hT.le
    (fun t ht => (probe_tangent B₀ hn hw h ht (hp t ht.1.le)).differentiableAt)
    (fun t ht => probe_nonneg B₀ hn hw ht.2 (hp t ht.1))
    ?_ ?_ hi (fun s => remainder_nonneg _ _ _ _ _ _) ?_
  · exact (((Integrable.const_mul he.integrable 3).const_mul (factor * (1:ℕ))).const_mul 2)
  · exact he.positive.mono fun _ hZ => cutoff_nonneg _ hZ.le
  filter_upwards [time_interior T,he.square] with s hs hsq
  rw [← clock_eq]
  exact differential_bound h hs (hp s hs.1.le) hn hw B₀ hsq r

theorem transfer (h : S.Limit φ u) (hp : ∀ t ≥ 0, PositiveDensity (u t))
    (hT : 0 < T) (he : Envelope (full b γ) u T Z)
    (B₀ : ∀ n, Terminal n) (index : ℕ → ℕ)
    (hi : Tendsto (fun n => n * ((∫ s in Ioc 0 T,
      discrepancy (full b γ) (approximate b γ (index n)) (u s)) / 2)) atTop (𝓝 0))
    (hb : Tendsto (fun n => walk S (B₀ n) (index n) u T T) atTop (𝓝 0)) :
    Tendsto (fun n => walk S (B₀ n) (index n) u T 0) atTop (𝓝 0) := by
  let δ := fun r n => (∫ s in Ioc 0 T, penalty (full b γ) n r (u s) (Z s)) +
    n * ((∫ s in Ioc 0 T, discrepancy (full b γ) (approximate b γ (index n)) (u s)) / 2)
  refine propagate (δ := δ) (J := accumulated (clockRate Z))
    (K := accumulated (clockRate Z) T)
    (fun r _ n hn => walk_chain h hp hT he hn (B₀ n) (index n) r) ?_ hb hT.le
  intro r hr
  simpa only [add_zero] using (he.price_limit h hp hr).add hi

end FengWangKac.Boltzmann.Continuation.Fluctuation
