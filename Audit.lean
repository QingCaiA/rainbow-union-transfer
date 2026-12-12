import Rainbow
import Lean

open Lean
set_option pp.funBinderTypes true

#print Rainbow.scale
#print Rainbow.cubeScale
#print Rainbow.pairs
#print Rainbow.mass
#print Rainbow.Caps
#print Rainbow.Matches
#print Rainbow.Graph.Copy
#print Rainbow.Graph.Universal
#print Rainbow.Graph.Circuit
#print Rainbow.Graph.HasCycle
#print Rainbow.Graph.Sparse
#print Rainbow.Safe
#print Rainbow.Union.Window
#print Rainbow.Union.cost
#print Rainbow.Union.Cert
#print Rainbow.Union.Robust
#print Rainbow.Union.mask
#print Rainbow.Union.allowance
#print Rainbow.Union.Hard
#print Rainbow.Union.rate
#print Rainbow.Union.Survives
#print Rainbow.Union.resilienceCost
#print Rainbow.Union.plus
#print Rainbow.Union.Fits
#print Rainbow.Union.part
#print Rainbow.Union.Ceiling
#print Rainbow.Union.Matched
#print Rainbow.Union.factor
#print Rainbow.Union.copies
#print Rainbow.Union.draw
#print Rainbow.Union.Planted
#print Rainbow.ForestOver
#print Rainbow.Bouquets
#print Rainbow.Book.adj
#print Rainbow.Book.arc
#print Rainbow.Graph.Wind
#print Rainbow.Gem.square
#print Rainbow.Book.Intersect
#print Rainbow.Book.Cover
#print Rainbow.Book.Limited
#print Rainbow.Gem.Flexible
#print Rainbow.Gem.Relaxed
#print Rainbow.Gem.Supply

-- Adaptive.lean
#check Rainbow.Union.trees
#print axioms Rainbow.Union.trees
#check Rainbow.Union.adaptive
#print axioms Rainbow.Union.adaptive

-- Addition.lean
#check Rainbow.Union.Fits.left
#print axioms Rainbow.Union.Fits.left
#check Rainbow.Union.Fits.right
#print axioms Rainbow.Union.Fits.right
#check Rainbow.Union.Fits.trans
#print axioms Rainbow.Union.Fits.trans
#check Rainbow.Union.Fits.pull
#print axioms Rainbow.Union.Fits.pull
#check Rainbow.Union.Fits.upper
#print axioms Rainbow.Union.Fits.upper
#check Rainbow.Union.Cert.restrict
#print axioms Rainbow.Union.Cert.restrict
#check Rainbow.Union.Robust.restrict
#print axioms Rainbow.Union.Robust.restrict
#check Rainbow.Union.Cert.add
#print axioms Rainbow.Union.Cert.add
#check Rainbow.Union.Robust.add
#print axioms Rainbow.Union.Robust.add

-- Allocate.lean
#check Rainbow.Gem.allocate
#print axioms Rainbow.Gem.allocate

-- AnyBudget.lean
#check Rainbow.any_budget
#print axioms Rainbow.any_budget

-- Applications.lean
#check Rainbow.Union.sandwich
#print axioms Rainbow.Union.sandwich
#check Rainbow.Union.repeat_graph
#print axioms Rainbow.Union.repeat_graph
#check Rainbow.Union.many_diamonds
#print axioms Rainbow.Union.many_diamonds
#check Rainbow.Union.many_gems
#print axioms Rainbow.Union.many_gems
#check Rainbow.Union.mixed_high
#print axioms Rainbow.Union.mixed_high
#check Rainbow.Union.mixed_middle
#print axioms Rainbow.Union.mixed_middle

-- Assembly.lean
#check Rainbow.Gem.exact_bill
#print axioms Rainbow.Gem.exact_bill
#check Rainbow.Gem.thin_split
#print axioms Rainbow.Gem.thin_split
#check Rainbow.Gem.sizes
#print axioms Rainbow.Gem.sizes
#check Rainbow.Gem.base_case
#print axioms Rainbow.Gem.base_case

-- Bands.lean
#check Rainbow.Layer.bands
#print axioms Rainbow.Layer.bands

-- Basic.lean

-- BigSpoke.lean
#check Rainbow.choose_block
#print axioms Rainbow.choose_block

-- Blocks.lean

-- BookGraph.lean
#check Rainbow.Book.simple
#print axioms Rainbow.Book.simple
#check Rainbow.Book.diamond_graph
#print axioms Rainbow.Book.diamond_graph
#check Rainbow.Book.from_pack
#print axioms Rainbow.Book.from_pack
#check Rainbow.Book.to_page
#print axioms Rainbow.Book.to_page
#check Rainbow.Book.page_ring
#print axioms Rainbow.Book.page_ring

-- Books.lean
#check Rainbow.Union.diamond_cert
#print axioms Rainbow.Union.diamond_cert
#check Rainbow.Union.diamond
#print axioms Rainbow.Union.diamond
#check Rainbow.Union.book_cert
#print axioms Rainbow.Union.book_cert
#check Rainbow.Union.gem_cert
#print axioms Rainbow.Union.gem_cert
#check Rainbow.Union.books
#print axioms Rainbow.Union.books
#check Rainbow.Union.gem
#print axioms Rainbow.Union.gem

-- BookUpper.lean
#check Rainbow.Book.grow
#print axioms Rainbow.Book.grow
#check Rainbow.Book.every_order
#print axioms Rainbow.Book.every_order
#check Rainbow.Book.parameters
#print axioms Rainbow.Book.parameters
#check Rainbow.Book.all_books
#print axioms Rainbow.Book.all_books

-- Bouquet.lean
#check Rainbow.Bouquets.mono
#print axioms Rainbow.Bouquets.mono
#check Rainbow.petal_card
#print axioms Rainbow.petal_card
#check Rainbow.Bouquets.info
#print axioms Rainbow.Bouquets.info
#check Rainbow.Bouquets.cyclic
#print axioms Rainbow.Bouquets.cyclic
#check Rainbow.Bouquets.oriented
#print axioms Rainbow.Bouquets.oriented
#check Rainbow.glue_injection
#print axioms Rainbow.glue_injection
#check Rainbow.glue_maps
#print axioms Rainbow.glue_maps
#check Rainbow.extend_petal
#print axioms Rainbow.extend_petal
#check Rainbow.Bouquets.extend
#print axioms Rainbow.Bouquets.extend
#check Rainbow.place_bouquets
#print axioms Rainbow.place_bouquets
#check Rainbow.two_petals
#print axioms Rainbow.two_petals
#check Rainbow.separated_petals
#print axioms Rainbow.separated_petals
#check Rainbow.bridged_rings
#print axioms Rainbow.bridged_rings

-- Budget.lean
#check Rainbow.scale_large
#print axioms Rainbow.scale_large
#check Rainbow.budget_of_divisors
#print axioms Rainbow.budget_of_divisors
#check Rainbow.eventual_strong
#print axioms Rainbow.eventual_strong
#check Rainbow.eventual_budget
#print axioms Rainbow.eventual_budget
#check Rainbow.square_budget
#print axioms Rainbow.square_budget

-- Certificate.lean
#check Rainbow.Union.log_nonneg
#print axioms Rainbow.Union.log_nonneg
#check Rainbow.Union.cost_base
#print axioms Rainbow.Union.cost_base
#check Rainbow.Union.cost_nonneg
#print axioms Rainbow.Union.cost_nonneg
#check Rainbow.Union.cost_sub
#print axioms Rainbow.Union.cost_sub
#check Rainbow.Union.Window.sub
#print axioms Rainbow.Union.Window.sub
#check Rainbow.Union.Window.size
#print axioms Rainbow.Union.Window.size
#check Rainbow.Union.Window.stretch
#print axioms Rainbow.Union.Window.stretch
#check Rainbow.Union.cost_stretch
#print axioms Rainbow.Union.cost_stretch
#check Rainbow.Union.Cert.weaken
#print axioms Rainbow.Union.Cert.weaken
#check Rainbow.Union.Robust.middle
#print axioms Rainbow.Union.Robust.middle
#check Rainbow.Union.mask_caps
#print axioms Rainbow.Union.mask_caps
#check Rainbow.Union.Cert.avoid
#print axioms Rainbow.Union.Cert.avoid

-- Charges.lean
#check Rainbow.Book.mass_eq
#print axioms Rainbow.Book.mass_eq
#check Rainbow.Book.twice_forward
#print axioms Rainbow.Book.twice_forward
#check Rainbow.Book.internal
#print axioms Rainbow.Book.internal
#check Rainbow.Book.total_price
#print axioms Rainbow.Book.total_price
#check Rainbow.Book.price_cap
#print axioms Rainbow.Book.price_cap
#check Rainbow.Book.star_price
#print axioms Rainbow.Book.star_price

-- Components.lean
#check Rainbow.Union.cut_iff
#print axioms Rainbow.Union.cut_iff
#check Rainbow.Union.part_fits
#print axioms Rainbow.Union.part_fits
#check Rainbow.Union.component_iff
#print axioms Rainbow.Union.component_iff
#check Rainbow.Union.components
#print axioms Rainbow.Union.components
#check Rainbow.Union.minimum
#print axioms Rainbow.Union.minimum

-- Counts.lean
#check Rainbow.mem_pairs
#print axioms Rainbow.mem_pairs
#check Rainbow.mem_nbr
#print axioms Rainbow.mem_nbr
#check Rainbow.mass_mono
#print axioms Rainbow.mass_mono
#check Rainbow.Caps.sub
#print axioms Rainbow.Caps.sub
#check Rainbow.mass_sum
#print axioms Rainbow.mass_sum
#check Rainbow.mass_le
#print axioms Rainbow.mass_le
#check Rainbow.mass_bound
#print axioms Rainbow.mass_bound
#check Rainbow.mass_rows
#print axioms Rainbow.mass_rows
#check Rainbow.across
#print axioms Rainbow.across
#check Rainbow.degree_bound
#print axioms Rainbow.degree_bound
#check Rainbow.mass_drop
#print axioms Rainbow.mass_drop
#check Rainbow.remove_loss
#print axioms Rainbow.remove_loss

-- Cross.lean
#check Rainbow.Layer.cross_square
#print axioms Rainbow.Layer.cross_square

-- Damage.lean
#check Rainbow.Union.diamond_damage
#print axioms Rainbow.Union.diamond_damage
#check Rainbow.Union.medium_damage
#print axioms Rainbow.Union.medium_damage

-- Delete.lean
#check Rainbow.charge
#print axioms Rainbow.charge
#check Rainbow.square_delete
#print axioms Rainbow.square_delete
#check Rainbow.forbidden_clean
#print axioms Rainbow.forbidden_clean
#check Rainbow.find_red
#print axioms Rainbow.find_red
#check Rainbow.cycle_delete
#print axioms Rainbow.cycle_delete

-- DiamondBound.lean
#check Rainbow.Book.local_bound
#print axioms Rainbow.Book.local_bound
#check Rainbow.Book.diamond_bound
#print axioms Rainbow.Book.diamond_bound

-- DiamondStep.lean
#check Rainbow.Book.union_cost
#print axioms Rainbow.Book.union_cost
#check Rainbow.Book.Grid.cost
#print axioms Rainbow.Book.Grid.cost
#check Rainbow.Book.Grid.disjoint_sides
#print axioms Rainbow.Book.Grid.disjoint_sides
#check Rainbow.Book.Grid.free_tip
#print axioms Rainbow.Book.Grid.free_tip
#check Rainbow.Book.Grid.compare_edges
#print axioms Rainbow.Book.Grid.compare_edges
#check Rainbow.Book.Grid.impossible
#print axioms Rainbow.Book.Grid.impossible
#check Rainbow.Book.delete_step
#print axioms Rainbow.Book.delete_step

-- Double.lean
#check Rainbow.double_bound
#print axioms Rainbow.double_bound
#check Rainbow.targets_cover
#print axioms Rainbow.targets_cover

-- Embed.lean
#check Rainbow.layer_nested
#print axioms Rainbow.layer_nested
#check Rainbow.layer_sub
#print axioms Rainbow.layer_sub
#check Rainbow.layer_next
#print axioms Rainbow.layer_next
#check Rainbow.place_forest
#print axioms Rainbow.place_forest
#check Rainbow.layer_mass
#print axioms Rainbow.layer_mass
#check Rainbow.layer_supply
#print axioms Rainbow.layer_supply
#check Rainbow.embed_pseudoforest
#print axioms Rainbow.embed_pseudoforest

-- EmbedDefs.lean
#check Rainbow.ring_next
#print axioms Rainbow.ring_next
#check Rainbow.Rings.info
#print axioms Rainbow.Rings.info
#check Rainbow.ForestOver.info
#print axioms Rainbow.ForestOver.info
#check Rainbow.ForestOver.mono
#print axioms Rainbow.ForestOver.mono
#check Rainbow.one_ring
#print axioms Rainbow.one_ring

-- EmbedGraph.lean
#check Rainbow.Graph.degree_two
#print axioms Rainbow.Graph.degree_two
#check Rainbow.Graph.find_cycle
#print axioms Rainbow.Graph.find_cycle
#check Rainbow.Graph.Circuit.sub
#print axioms Rainbow.Graph.Circuit.sub
#check Rainbow.Graph.Circuit.arc
#print axioms Rainbow.Graph.Circuit.arc
#check Rainbow.Graph.Circuit.two
#print axioms Rainbow.Graph.Circuit.two
#check Rainbow.Graph.Circuit.neighbors
#print axioms Rainbow.Graph.Circuit.neighbors
#check Rainbow.Graph.Circuit.exhaust
#print axioms Rainbow.Graph.Circuit.exhaust
#check Rainbow.Graph.Circuit.avoid
#print axioms Rainbow.Graph.Circuit.avoid
#check Rainbow.Graph.orient_regular
#print axioms Rainbow.Graph.orient_regular
#check Rainbow.Graph.orient
#print axioms Rainbow.Graph.orient
#check Rainbow.Graph.oriented
#print axioms Rainbow.Graph.oriented

-- EmbedRings.lean
#check Rainbow.cyclic_copy_ring
#print axioms Rainbow.cyclic_copy_ring
#check Rainbow.RingSupply.spare
#print axioms Rainbow.RingSupply.spare
#check Rainbow.tint_eq
#print axioms Rainbow.tint_eq
#check Rainbow.place_rings
#print axioms Rainbow.place_rings

-- Energy.lean
#check Rainbow.Layer.bad_total
#print axioms Rainbow.Layer.bad_total
#check Rainbow.Layer.spill_bound
#print axioms Rainbow.Layer.spill_bound
#check Rainbow.Layer.energy
#print axioms Rainbow.Layer.energy

-- Exact.lean
#check Rainbow.Book.exact_host
#print axioms Rainbow.Book.exact_host
#check Rainbow.Book.rename
#print axioms Rainbow.Book.rename
#check Rainbow.Book.base_host
#print axioms Rainbow.Book.base_host

-- ExtendThin.lean
#check Rainbow.Gem.any_larger
#print axioms Rainbow.Gem.any_larger

-- FanBudget.lean
#check Rainbow.cubeScale_pow
#print axioms Rainbow.cubeScale_pow
#check Rainbow.book_budget
#print axioms Rainbow.book_budget

-- FanGraph.lean
#check Rainbow.Graph.wind_sym
#print axioms Rainbow.Graph.wind_sym
#check Rainbow.Graph.wind_loop
#print axioms Rainbow.Graph.wind_loop
#check Rainbow.Graph.wind_iff
#print axioms Rainbow.Graph.wind_iff
#check Rainbow.Graph.butterfly_degeneracy
#print axioms Rainbow.Graph.butterfly_degeneracy
#check Rainbow.Graph.butterfly_not_sparse
#print axioms Rainbow.Graph.butterfly_not_sparse

-- Finish.lean
#check Rainbow.Layer.finish
#print axioms Rainbow.Layer.finish

-- Finite.lean
#check Rainbow.square_bound
#print axioms Rainbow.square_bound
#check Rainbow.square
#print axioms Rainbow.square
#check Rainbow.cycle_bound
#print axioms Rainbow.cycle_bound
#check Rainbow.bound_mono
#print axioms Rainbow.bound_mono
#check Rainbow.protected_ring
#print axioms Rainbow.protected_ring
#check Rainbow.force
#print axioms Rainbow.force

-- Flowers.lean
#check Rainbow.Union.cover_draw
#print axioms Rainbow.Union.cover_draw
#check Rainbow.Union.planted_iff
#print axioms Rainbow.Union.planted_iff
#check Rainbow.Union.clean_petal
#print axioms Rainbow.Union.clean_petal
#check Rainbow.Union.clean_bouquets
#print axioms Rainbow.Union.clean_bouquets
#check Rainbow.Union.rooted_supply
#print axioms Rainbow.Union.rooted_supply
#check Rainbow.Union.flower_robust
#print axioms Rainbow.Union.flower_robust

-- Forcing.lean
#check Rainbow.Union.hard_high
#print axioms Rainbow.Union.hard_high
#check Rainbow.Union.hard_middle
#print axioms Rainbow.Union.hard_middle
#check Rainbow.Union.hard
#print axioms Rainbow.Union.hard
#check Rainbow.Union.joint
#print axioms Rainbow.Union.joint

-- Four.lean
#check Rainbow.Graph.four_cycle
#print axioms Rainbow.Graph.four_cycle
#check Rainbow.Graph.degeneracy
#print axioms Rainbow.Graph.degeneracy

-- Frame.lean
#check Rainbow.Book.Frame.pos
#print axioms Rainbow.Book.Frame.pos
#check Rainbow.Book.Frame.sp
#print axioms Rainbow.Book.Frame.sp
#check Rainbow.Book.Frame.shortD
#print axioms Rainbow.Book.Frame.shortD
#check Rainbow.Book.Frame.shortJ
#print axioms Rainbow.Book.Frame.shortJ
#check Rainbow.Book.Frame.large_cap
#print axioms Rainbow.Book.Frame.large_cap
#check Rainbow.Book.Frame.nr
#print axioms Rainbow.Book.Frame.nr
#check Rainbow.Book.Frame.exceptions
#print axioms Rainbow.Book.Frame.exceptions
#check Rainbow.Book.Frame.dim
#print axioms Rainbow.Book.Frame.dim
#check Rainbow.Book.Frame.total
#print axioms Rainbow.Book.Frame.total
#check Rainbow.Book.Frame.enough
#print axioms Rainbow.Book.Frame.enough

-- Frequency.lean
#check Rainbow.mentions_total
#print axioms Rainbow.mentions_total
#check Rainbow.rare
#print axioms Rainbow.rare
#check Rainbow.frequent_card
#print axioms Rainbow.frequent_card
#check Rainbow.light
#print axioms Rainbow.light
#check Rainbow.heavy_mass
#print axioms Rainbow.heavy_mass
#check Rainbow.row_sum_le
#print axioms Rainbow.row_sum_le
#check Rainbow.centres
#print axioms Rainbow.centres

-- Fringe.lean
#check Rainbow.ForestOver.bounds
#print axioms Rainbow.ForestOver.bounds
#check Rainbow.ForestOver.orient
#print axioms Rainbow.ForestOver.orient
#check Rainbow.fringe_layers
#print axioms Rainbow.fringe_layers
#check Rainbow.Union.Robust.forest
#print axioms Rainbow.Union.Robust.forest
#check Rainbow.Union.Matched.forest
#print axioms Rainbow.Union.Matched.forest

-- GemDegree.lean
#check Rainbow.Gem.few_light
#print axioms Rainbow.Gem.few_light
#check Rainbow.Gem.small_row
#print axioms Rainbow.Gem.small_row
#check Rainbow.Gem.bright_size
#print axioms Rainbow.Gem.bright_size

-- GemLayers.lean
#check Rainbow.Gem.layers
#print axioms Rainbow.Gem.layers

-- GemLower.lean
#check Rainbow.Gem.gem_bound
#print axioms Rainbow.Gem.gem_bound

-- Graph.lean
#check Rainbow.Graph.copy_iff
#print axioms Rainbow.Graph.copy_iff
#check Rainbow.Graph.universal_iff
#print axioms Rainbow.Graph.universal_iff
#check Rainbow.Graph.threshold
#print axioms Rainbow.Graph.threshold
#check Rainbow.Graph.edge_insert
#print axioms Rainbow.Graph.edge_insert
#check Rainbow.Graph.connected_sparse
#print axioms Rainbow.Graph.connected_sparse
#check Rainbow.Graph.dense_cycle
#print axioms Rainbow.Graph.dense_cycle
#check Rainbow.Graph.unicyclic_threshold
#print axioms Rainbow.Graph.unicyclic_threshold

-- Grid.lean
#check Rainbow.Book.select_grid
#print axioms Rainbow.Book.select_grid
#check Rainbow.Book.Grid.left
#print axioms Rainbow.Book.Grid.left
#check Rainbow.Book.Grid.tip
#print axioms Rainbow.Book.Grid.tip
#check Rainbow.Book.Grid.right
#print axioms Rainbow.Book.Grid.right
#check Rainbow.Book.Grid.apart
#print axioms Rainbow.Book.Grid.apart
#check Rainbow.Book.Grid.color
#print axioms Rainbow.Book.Grid.color
#check Rainbow.Book.Grid.red
#print axioms Rainbow.Book.Grid.red
#check Rainbow.Book.Grid.light
#print axioms Rainbow.Book.Grid.light
#check Rainbow.Book.Grid.columns
#print axioms Rainbow.Book.Grid.columns
#check Rainbow.Book.Grid.lift_left
#print axioms Rainbow.Book.Grid.lift_left
#check Rainbow.Book.Grid.lift_right
#print axioms Rainbow.Book.Grid.lift_right
#check Rainbow.Book.Grid.repeat_color
#print axioms Rainbow.Book.Grid.repeat_color

-- GridCosts.lean
#check Rainbow.Book.Grid.units
#print axioms Rainbow.Book.Grid.units
#check Rainbow.Book.Grid.deviation
#print axioms Rainbow.Book.Grid.deviation
#check Rainbow.Book.Grid.red_again
#print axioms Rainbow.Book.Grid.red_again
#check Rainbow.Book.Grid.spine_red
#print axioms Rainbow.Book.Grid.spine_red
#check Rainbow.Book.Grid.thin_cost
#print axioms Rainbow.Book.Grid.thin_cost
#check Rainbow.Book.Grid.expensive
#print axioms Rainbow.Book.Grid.expensive
#check Rainbow.Book.Grid.thick_cost
#print axioms Rainbow.Book.Grid.thick_cost

-- GroupCosts.lean
#check Rainbow.Gem.inside_cap
#print axioms Rainbow.Gem.inside_cap
#check Rainbow.Gem.outside_cap
#print axioms Rainbow.Gem.outside_cap
#check Rainbow.Gem.right_sym
#print axioms Rainbow.Gem.right_sym
#check Rainbow.Gem.sum_outside
#print axioms Rainbow.Gem.sum_outside
#check Rainbow.Gem.sum_inside
#print axioms Rainbow.Gem.sum_inside
#check Rainbow.Gem.right_mass
#print axioms Rainbow.Gem.right_mass
#check Rainbow.Gem.group_total
#print axioms Rainbow.Gem.group_total

-- Grow.lean
#check Rainbow.mem_ends
#print axioms Rainbow.mem_ends
#check Rainbow.EndPath.close
#print axioms Rainbow.EndPath.close
#check Rainbow.end_step
#print axioms Rainbow.end_step
#check Rainbow.thin_bound
#print axioms Rainbow.thin_bound

-- Guard.lean
#check Rainbow.guards
#print axioms Rainbow.guards

-- Harmonic.lean
#check Rainbow.harmonic
#print axioms Rainbow.harmonic

-- Holes.lean
#check Rainbow.Book.pack_safe
#print axioms Rainbow.Book.pack_safe
#check Rainbow.Book.no_two
#print axioms Rainbow.Book.no_two
#check Rainbow.Book.diamond_lists
#print axioms Rainbow.Book.diamond_lists

-- Hot.lean
#check Rainbow.Gem.seven
#print axioms Rainbow.Gem.seven
#check Rainbow.Gem.rev
#print axioms Rainbow.Gem.rev
#check Rainbow.Gem.flip
#print axioms Rainbow.Gem.flip
#check Rainbow.Gem.join_colour
#print axioms Rainbow.Gem.join_colour
#check Rainbow.Gem.compare_spines
#print axioms Rainbow.Gem.compare_spines

-- Incidence.lean
#check Rainbow.Petals.mentions_total
#print axioms Rainbow.Petals.mentions_total
#check Rainbow.Petals.rare
#print axioms Rainbow.Petals.rare
#check Rainbow.Petals.frequent_card
#print axioms Rainbow.Petals.frequent_card
#check Rainbow.Petals.rare_union
#print axioms Rainbow.Petals.rare_union

-- Ledger.lean
#check Rainbow.Gem.symmetric
#print axioms Rainbow.Gem.symmetric
#check Rainbow.Gem.mixed_cost
#print axioms Rainbow.Gem.mixed_cost
#check Rainbow.Gem.bill_add
#print axioms Rainbow.Gem.bill_add
#check Rainbow.Gem.split_mass
#print axioms Rainbow.Gem.split_mass
#check Rainbow.Gem.bill_sum
#print axioms Rainbow.Gem.bill_sum
#check Rainbow.Gem.ledger
#print axioms Rainbow.Gem.ledger

-- Light.lean
#check Rainbow.Book.few_light
#print axioms Rainbow.Book.few_light
#check Rainbow.Book.small_row
#print axioms Rainbow.Book.small_row
#check Rainbow.Book.bright_size
#print axioms Rainbow.Book.bright_size
#check Rainbow.Book.short_lists
#print axioms Rainbow.Book.short_lists
#check Rainbow.Book.unlisted
#print axioms Rainbow.Book.unlisted

-- ListBound.lean
#check Rainbow.sparse_lists
#print axioms Rainbow.sparse_lists

-- Loads.lean
#check Rainbow.Layer.load_flip
#print axioms Rainbow.Layer.load_flip
#check Rainbow.Layer.charge_flip
#print axioms Rainbow.Layer.charge_flip
#check Rainbow.Layer.Links.dest
#print axioms Rainbow.Layer.Links.dest
#check Rainbow.Layer.Links.size
#print axioms Rainbow.Layer.Links.size
#check Rainbow.Layer.Links.total
#print axioms Rainbow.Layer.Links.total
#check Rainbow.Layer.Links.cap
#print axioms Rainbow.Layer.Links.cap
#check Rainbow.Layer.Links.floor_bound
#print axioms Rainbow.Layer.Links.floor_bound
#check Rainbow.Layer.Links.cap_all
#print axioms Rainbow.Layer.Links.cap_all

-- Local.lean
#check Rainbow.Layer.local_square
#print axioms Rainbow.Layer.local_square

-- MassBound.lean
#check Rainbow.Layer.reduced
#print axioms Rainbow.Layer.reduced
#check Rainbow.Layer.lists_mass
#print axioms Rainbow.Layer.lists_mass

-- Medium.lean
#check Rainbow.Layer.slice_card
#print axioms Rainbow.Layer.slice_card

-- Observer.lean
#check Rainbow.Layer.visible_sub
#print axioms Rainbow.Layer.visible_sub
#check Rainbow.Layer.observer_bound
#print axioms Rainbow.Layer.observer_bound

-- Omissions.lean
#check Rainbow.Gem.short_lists
#print axioms Rainbow.Gem.short_lists
#check Rainbow.Gem.unlisted
#print axioms Rainbow.Gem.unlisted

-- Packing.lean
#check Rainbow.Book.extend
#print axioms Rainbow.Book.extend
#check Rainbow.Book.transversal
#print axioms Rainbow.Book.transversal

-- Paired.lean
#check Rainbow.Book.paint_mass
#print axioms Rainbow.Book.paint_mass
#check Rainbow.Book.paired
#print axioms Rainbow.Book.paired

-- Payments.lean
#check Rainbow.Book.pay
#print axioms Rainbow.Book.pay
#check Rainbow.Book.row_ok
#print axioms Rainbow.Book.row_ok
#check Rainbow.Book.collect
#print axioms Rainbow.Book.collect

-- Peel.lean
#check Rainbow.low
#print axioms Rainbow.low
#check Rainbow.core_loss
#print axioms Rainbow.core_loss
#check Rainbow.peel
#print axioms Rainbow.peel

-- Prune.lean
#check Rainbow.Layer.prune
#print axioms Rainbow.Layer.prune

-- Radial.lean
#check Rainbow.radial_bound
#print axioms Rainbow.radial_bound

-- Rank.lean
#check Rainbow.Layer.leaves_le
#print axioms Rainbow.Layer.leaves_le
#check Rainbow.Layer.height_le
#print axioms Rainbow.Layer.height_le
#check Rainbow.Layer.height_attained
#print axioms Rainbow.Layer.height_attained
#check Rainbow.Layer.low_card
#print axioms Rainbow.Layer.low_card

-- Realize.lean
#check Rainbow.Realization.glue_sym
#print axioms Rainbow.Realization.glue_sym
#check Rainbow.Realization.glue_mass
#print axioms Rainbow.Realization.glue_mass
#check Rainbow.Realization.glue_cycle
#print axioms Rainbow.Realization.glue_cycle
#check Rainbow.Realization.on_set
#print axioms Rainbow.Realization.on_set
#check Rainbow.realize
#print axioms Rainbow.realize

-- Rectangle.lean
#check Rainbow.Rectangle.mem_live
#print axioms Rainbow.Rectangle.mem_live
#check Rainbow.Rectangle.total_live
#print axioms Rainbow.Rectangle.total_live
#check Rainbow.Rectangle.debit
#print axioms Rainbow.Rectangle.debit
#check Rainbow.Rectangle.fill
#print axioms Rainbow.Rectangle.fill

-- Relaxed.lean

-- Reserve.lean
#check Rainbow.Gem.reserve
#print axioms Rainbow.Gem.reserve

-- Resilience.lean
#check Rainbow.Union.Survives.safe
#print axioms Rainbow.Union.Survives.safe
#check Rainbow.Union.deletion_charge
#print axioms Rainbow.Union.deletion_charge
#check Rainbow.Union.Cert.resilient
#print axioms Rainbow.Union.Cert.resilient
#check Rainbow.Union.resilient_joint
#print axioms Rainbow.Union.resilient_joint

-- Results.lean
#check Rainbow.Gem.host_size
#print axioms Rainbow.Gem.host_size
#check Rainbow.Gem.universal_thin
#print axioms Rainbow.Gem.universal_thin

-- Return.lean
#check Rainbow.deep_sub
#print axioms Rainbow.deep_sub
#check Rainbow.deep_loss
#print axioms Rainbow.deep_loss
#check Rainbow.step_out
#print axioms Rainbow.step_out
#check Rainbow.return_path
#print axioms Rainbow.return_path
#check Rainbow.seed
#print axioms Rainbow.seed
#check Rainbow.return_forced
#print axioms Rainbow.return_forced
#check Rainbow.square_low
#print axioms Rainbow.square_low

-- Root.lean

-- Roots.lean
#check Rainbow.block_lists
#print axioms Rainbow.block_lists
#check Rainbow.no_roots
#print axioms Rainbow.no_roots
#check Rainbow.supply_mono
#print axioms Rainbow.supply_mono
#check Rainbow.logCard_mono
#print axioms Rainbow.logCard_mono
#check Rainbow.mem_abundant
#print axioms Rainbow.mem_abundant
#check Rainbow.root_choice
#print axioms Rainbow.root_choice

-- Rotate.lean
#check Rainbow.rotate_root
#print axioms Rainbow.rotate_root

-- Row.lean
#check Rainbow.Layer.Links.band_row
#print axioms Rainbow.Layer.Links.band_row

-- Safe.lean
#check Rainbow.Safe.copy
#print axioms Rainbow.Safe.copy
#check Rainbow.Safe.mono
#print axioms Rainbow.Safe.mono

-- Screen.lean
#check Rainbow.Layer.screen
#print axioms Rainbow.Layer.screen

-- Shield.lean
#check Rainbow.Book.Touch.flip
#print axioms Rainbow.Book.Touch.flip
#check Rainbow.Book.no_three
#print axioms Rainbow.Book.no_three
#check Rainbow.Book.paint_sym
#print axioms Rainbow.Book.paint_sym
#check Rainbow.Book.protected_paint
#print axioms Rainbow.Book.protected_paint

-- Shift.lean
#check Rainbow.Book.shifted_harmonic
#print axioms Rainbow.Book.shifted_harmonic

-- Simultaneous.lean
#check Rainbow.witness
#print axioms Rainbow.witness
#check Rainbow.square_witness
#print axioms Rainbow.square_witness
#check Rainbow.simultaneous
#print axioms Rainbow.simultaneous

-- Slots.lean
#check Rainbow.Gem.v_small
#print axioms Rainbow.Gem.v_small
#check Rainbow.Gem.v_bound
#print axioms Rainbow.Gem.v_bound
#check Rainbow.Gem.slots
#print axioms Rainbow.Gem.slots

-- SmallRow.lean
#check Rainbow.mem_fault
#print axioms Rainbow.mem_fault
#check Rainbow.listed_spokes
#print axioms Rainbow.listed_spokes
#check Rainbow.listed_row
#print axioms Rainbow.listed_row

-- Sparse.lean
#check Rainbow.Union.Robust.merge
#print axioms Rainbow.Union.Robust.merge
#check Rainbow.Union.flower
#print axioms Rainbow.Union.flower
#check Rainbow.Union.rings
#print axioms Rainbow.Union.rings
#check Rainbow.Union.pseudo
#print axioms Rainbow.Union.pseudo
#check Rainbow.Union.of_cover
#print axioms Rainbow.Union.of_cover
#check Rainbow.Union.sparse
#print axioms Rainbow.Union.sparse
#check Rainbow.Union.cyclic_sparse
#print axioms Rainbow.Union.cyclic_sparse

-- Sparsity.lean
#check Rainbow.Gem.thin_map
#print axioms Rainbow.Gem.thin_map
#check Rainbow.Gem.thin_grow
#print axioms Rainbow.Gem.thin_grow
#check Rainbow.Gem.thin_paint
#print axioms Rainbow.Gem.thin_paint
#check Rainbow.Gem.edge_bound
#print axioms Rainbow.Gem.edge_bound
#check Rainbow.Gem.no_gem
#print axioms Rainbow.Gem.no_gem
#check Rainbow.Gem.no_book
#print axioms Rainbow.Gem.no_book

-- SpineDegree.lean
#check Rainbow.Book.count_same
#print axioms Rainbow.Book.count_same
#check Rainbow.Book.row_palette
#print axioms Rainbow.Book.row_palette

-- Spines.lean
#check Rainbow.Book.mem_sel
#print axioms Rainbow.Book.mem_sel
#check Rainbow.Book.all_count
#print axioms Rainbow.Book.all_count
#check Rainbow.Book.smaller
#print axioms Rainbow.Book.smaller
#check Rainbow.Book.split_count
#print axioms Rainbow.Book.split_count
#check Rainbow.Book.swap_count
#print axioms Rainbow.Book.swap_count
#check Rainbow.Book.times
#print axioms Rainbow.Book.times
#check Rainbow.Book.below
#print axioms Rainbow.Book.below
#check Rainbow.Book.by_label
#print axioms Rainbow.Book.by_label
#check Rainbow.Book.freq_sum
#print axioms Rainbow.Book.freq_sum
#check Rainbow.Book.mem_pop
#print axioms Rainbow.Book.mem_pop
#check Rainbow.Book.pop_bound
#print axioms Rainbow.Book.pop_bound
#check Rainbow.Book.total_rows
#print axioms Rainbow.Book.total_rows
#check Rainbow.Book.both
#print axioms Rainbow.Book.both

-- Square.lean

-- Star.lean
#check Rainbow.Sparse.used
#print axioms Rainbow.Sparse.used
#check Rainbow.Sparse.room
#print axioms Rainbow.Sparse.room
#check Rainbow.fresh
#print axioms Rainbow.fresh
#check Rainbow.next_trail
#print axioms Rainbow.next_trail
#check Rainbow.Sparse.path
#print axioms Rainbow.Sparse.path
#check Rainbow.collision
#print axioms Rainbow.collision
#check Rainbow.Sparse.cycle
#print axioms Rainbow.Sparse.cycle
#check Rainbow.big_star
#print axioms Rainbow.big_star

-- Supply.lean
#check Rainbow.Gem.build
#print axioms Rainbow.Gem.build
#check Rainbow.Gem.gem_lists
#print axioms Rainbow.Gem.gem_lists
#check Rainbow.Gem.book_lists
#print axioms Rainbow.Gem.book_lists

-- Threshold.lean
#check Rainbow.RingIn.copy
#print axioms Rainbow.RingIn.copy
#check Rainbow.family_budget
#print axioms Rainbow.family_budget
#check Rainbow.pseudoforest_divisor
#print axioms Rainbow.pseudoforest_divisor
#check Rainbow.pseudoforest_lower
#print axioms Rainbow.pseudoforest_lower
#check Rainbow.square_lower
#print axioms Rainbow.square_lower
#check Rainbow.cyclic_upper
#print axioms Rainbow.cyclic_upper
#check Rainbow.pseudoforest_threshold
#print axioms Rainbow.pseudoforest_threshold
#check Rainbow.cycle_threshold
#print axioms Rainbow.cycle_threshold
#check Rainbow.square_threshold
#print axioms Rainbow.square_threshold

-- Thresholds.lean
#check Rainbow.Union.Ceiling.up
#print axioms Rainbow.Union.Ceiling.up
#check Rainbow.Union.Matched.left
#print axioms Rainbow.Union.Matched.left
#check Rainbow.Union.Matched.right
#print axioms Rainbow.Union.Matched.right
#check Rainbow.Union.Matched.add
#print axioms Rainbow.Union.Matched.add
#check Rainbow.Union.rate_large
#print axioms Rainbow.Union.rate_large
#check Rainbow.Union.Matched.order
#print axioms Rainbow.Union.Matched.order
#check Rainbow.Union.high_order
#print axioms Rainbow.Union.high_order
#check Rainbow.Union.middle_order
#print axioms Rainbow.Union.middle_order
#check Rainbow.Union.cycle_ceiling
#print axioms Rainbow.Union.cycle_ceiling

-- Tips.lean
#check Rainbow.Book.cap_many
#print axioms Rainbow.Book.cap_many
#check Rainbow.Book.star_fiber
#print axioms Rainbow.Book.star_fiber
#check Rainbow.Book.not_small
#print axioms Rainbow.Book.not_small

-- Trail.lean
#check Rainbow.mem_vert
#print axioms Rainbow.mem_vert
#check Rainbow.mem_link
#print axioms Rainbow.mem_link
#check Rainbow.verts_le
#print axioms Rainbow.verts_le
#check Rainbow.links_le
#print axioms Rainbow.links_le
#check Rainbow.Trail.start
#print axioms Rainbow.Trail.start
#check Rainbow.snoc_old
#print axioms Rainbow.snoc_old
#check Rainbow.snoc_last
#print axioms Rainbow.snoc_last
#check Rainbow.add_inj
#print axioms Rainbow.add_inj
#check Rainbow.Trail.diff_snoc
#print axioms Rainbow.Trail.diff_snoc
#check Rainbow.Trail.step
#print axioms Rainbow.Trail.step
#check Rainbow.Trail.close
#print axioms Rainbow.Trail.close
#check Rainbow.verts_snoc
#print axioms Rainbow.verts_snoc
#check Rainbow.links_snoc
#print axioms Rainbow.links_snoc
#check Rainbow.Trail.clean
#print axioms Rainbow.Trail.clean
#check Rainbow.RingIn.mono
#print axioms Rainbow.RingIn.mono

-- Transfer.lean
#check Rainbow.Book.three_choices
#print axioms Rainbow.Book.three_choices
#check Rainbow.Book.transfer
#print axioms Rainbow.Book.transfer

-- Upper.lean
#check Rainbow.Cuts.parameters
#print axioms Rainbow.Cuts.parameters
#check Rainbow.upper
#print axioms Rainbow.upper

-- UpperCuts.lean
#check Rainbow.Cuts.refund
#print axioms Rainbow.Cuts.refund
#check Rainbow.Cuts.spent
#print axioms Rainbow.Cuts.spent
#check Rainbow.Cuts.afford
#print axioms Rainbow.Cuts.afford
#check Rainbow.Cuts.splitCut
#print axioms Rainbow.Cuts.splitCut
#check Rainbow.Cuts.star
#print axioms Rainbow.Cuts.star
#check Rainbow.Cuts.pull
#print axioms Rainbow.Cuts.pull
#check Rainbow.Cuts.pullMany
#print axioms Rainbow.Cuts.pullMany
#check Rainbow.Cuts.base
#print axioms Rainbow.Cuts.base
#check Rainbow.Cuts.emptyReady
#print axioms Rainbow.Cuts.emptyReady
#check Rainbow.Cuts.manyZero
#print axioms Rainbow.Cuts.manyZero
#check Rainbow.Cuts.manyOne
#print axioms Rainbow.Cuts.manyOne
#check Rainbow.Cuts.stepEdges
#print axioms Rainbow.Cuts.stepEdges
#check Rainbow.Cuts.twice
#print axioms Rainbow.Cuts.twice
#check Rainbow.Cuts.cross
#print axioms Rainbow.Cuts.cross
#check Rainbow.Cuts.least
#print axioms Rainbow.Cuts.least
#check Rainbow.Cuts.clusters
#print axioms Rainbow.Cuts.clusters
#check Rainbow.Cuts.stars
#print axioms Rainbow.Cuts.stars

-- UpperGrowth.lean
#check Rainbow.Cuts.grow
#print axioms Rainbow.Cuts.grow
#check Rainbow.Cuts.mass_le
#print axioms Rainbow.Cuts.mass_le
#check Rainbow.Cuts.total_le
#print axioms Rainbow.Cuts.total_le
#check Rainbow.Cuts.mass_spend
#print axioms Rainbow.Cuts.mass_spend
#check Rainbow.Cuts.stillLarge
#print axioms Rainbow.Cuts.stillLarge
#check Rainbow.Cuts.trim
#print axioms Rainbow.Cuts.trim
#check Rainbow.Cuts.reserve
#print axioms Rainbow.Cuts.reserve
#check Rainbow.Cuts.exactOrder
#print axioms Rainbow.Cuts.exactOrder
#check Rainbow.Cuts.extend
#print axioms Rainbow.Cuts.extend

-- UpperPlan.lean

-- UpperPotential.lean
#check Rainbow.Cuts.save
#print axioms Rainbow.Cuts.save
#check Rainbow.Cuts.progress
#print axioms Rainbow.Cuts.progress

-- UpperSplit.lean
#check Rainbow.Cuts.splitSize
#print axioms Rainbow.Cuts.splitSize

-- Wind.lean
#check Rainbow.Union.wind_robust
#print axioms Rainbow.Union.wind_robust
#check Rainbow.Union.wind
#print axioms Rainbow.Union.wind

-- Windmill.lean
#check Rainbow.Blade.five
#print axioms Rainbow.Blade.five
#check Rainbow.Fan.mono
#print axioms Rainbow.Fan.mono
#check Rainbow.butterfly_iff
#print axioms Rainbow.butterfly_iff
#check Rainbow.fan_transversals
#print axioms Rainbow.fan_transversals
#check Rainbow.fan_blocks
#print axioms Rainbow.fan_blocks
#check Rainbow.fan_ring
#print axioms Rainbow.fan_ring

run_cmd do
  let env ← getEnv
  let mut decls : Std.HashSet Name := {}
  for moduleName in env.header.moduleNames, info in env.header.moduleData do
    if (`Rainbow).isPrefixOf moduleName then
      for id in info.constNames do decls := decls.insert id
  if decls.isEmpty then throwError "Empty library"
  let action : CollectAxioms.M Unit := decls.toArray.forM CollectAxioms.collect
  let (_, state) := (action.run env).run {}
  for ax in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError "Unapproved axiom {ax}"
  logInfo m!"PASS transitive axiom audit for {decls.size} declarations, union {state.axioms}"
